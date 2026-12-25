use std::collections::VecDeque;
use std::fmt;

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct CellAddr(u64);

impl CellAddr {
    pub const fn pack(slot: u32, generation: u32) -> CellAddr {
        CellAddr(((slot as u64) << 32) | generation as u64)
    }

    pub const fn slot(self) -> u32 {
        (self.0 >> 32) as u32
    }

    pub const fn generation(self) -> u32 {
        self.0 as u32
    }

    pub const fn unpack(self) -> (u32, u32) {
        (self.slot(), self.generation())
    }
}

impl fmt::Display for CellAddr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.slot(), self.generation())
    }
}

impl fmt::Debug for CellAddr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CellAddr({}:{})", self.slot(), self.generation())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellError {
    Stopped,
    Busy,
    Pending,
}

#[derive(Debug)]
enum Slot<S, M> {
    Free { generation: u32 },
    Live {
        generation: u32,
        state: S,
        waiting: VecDeque<M>,
        closing: bool,
    },
    Retired,
}

#[derive(Debug)]
pub struct CellTable<S, M> {
    slots: Vec<Slot<S, M>>,
    free: Vec<u32>,
}

impl<S, M> Default for CellTable<S, M> {
    fn default() -> Self {
        CellTable {
            slots: Vec::new(),
            free: Vec::new(),
        }
    }
}

impl<S, M> CellTable<S, M> {
    pub fn new() -> Self {
        CellTable::default()
    }

    pub fn create(&mut self, state: S) -> CellAddr {
        if let Some(index) = self.free.pop() {
            let generation = match &self.slots[index as usize] {
                Slot::Free { generation } => *generation,
                _ => unreachable!("свободный слот не числится живым"),
            };
            self.slots[index as usize] = Slot::Live {
                generation,
                state,
                waiting: VecDeque::new(),
                closing: false,
            };
            return CellAddr::pack(index, generation);
        }
        let index = u32::try_from(self.slots.len())
            .expect("индекс слота помещается в 32 бита");
        self.slots.push(Slot::Live {
            generation: 1,
            state,
            waiting: VecDeque::new(),
            closing: false,
        });
        CellAddr::pack(index, 1)
    }

    pub fn is_alive(&self, addr: CellAddr) -> bool {
        matches!(
            self.slots.get(addr.slot() as usize),
            Some(Slot::Live { generation, .. })
                if *generation == addr.generation()
        )
    }

    pub fn slots(&self) -> usize {
        self.slots.len()
    }

    pub fn alive_slots(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| matches!(slot, Slot::Live { .. }))
            .count()
    }

    fn slot(&self, addr: CellAddr) -> Result<&Slot<S, M>, CellError> {
        let slot = self
            .slots
            .get(addr.slot() as usize)
            .ok_or(CellError::Stopped)?;
        let alive = matches!(
            slot,
            Slot::Live { generation, .. }
                if *generation == addr.generation()
        );
        if alive {
            Ok(slot)
        } else {
            Err(CellError::Stopped)
        }
    }

    fn slot_mut(
        &mut self,
        addr: CellAddr,
    ) -> Result<&mut Slot<S, M>, CellError> {
        let slot = self
            .slots
            .get_mut(addr.slot() as usize)
            .ok_or(CellError::Stopped)?;
        let alive = matches!(
            slot,
            Slot::Live { generation, .. }
                if *generation == addr.generation()
        );
        if alive {
            Ok(slot)
        } else {
            Err(CellError::Stopped)
        }
    }

    pub fn resolve(&self, addr: CellAddr) -> Result<&S, CellError> {
        match self.slot(addr)? {
            Slot::Live {
                state,
                closing: false,
                ..
            } => Ok(state),
            _ => Err(CellError::Busy),
        }
    }

    pub fn resolve_mut(
        &mut self,
        addr: CellAddr,
    ) -> Result<&mut S, CellError> {
        match self.slot_mut(addr)? {
            Slot::Live {
                state,
                closing: false,
                ..
            } => Ok(state),
            _ => Err(CellError::Busy),
        }
    }

    pub fn enqueue(
        &mut self,
        addr: CellAddr,
        message: M,
    ) -> Result<(), CellError> {
        let slot = self.slot_mut(addr)?;
        let Slot::Live { waiting, .. } = slot else {
            unreachable!("живой слот — это `Live`");
        };
        waiting.push_back(message);
        Ok(())
    }

    pub fn pop_next(
        &mut self,
        addr: CellAddr,
    ) -> Result<Option<M>, CellError> {
        let slot = self.slot_mut(addr)?;
        let Slot::Live { waiting, .. } = slot else {
            unreachable!("живой слот — это `Live`");
        };
        Ok(waiting.pop_front())
    }

    pub fn begin_close(
        &mut self,
        addr: CellAddr,
    ) -> Result<(), CellError> {
        let slot = self.slot_mut(addr)?;
        let Slot::Live { closing, .. } = slot else {
            unreachable!("живой слот — это `Live`");
        };
        *closing = true;
        Ok(())
    }

    pub fn finish_close(
        &mut self,
        addr: CellAddr,
    ) -> Result<(), CellError> {
        let slot = self.slot(addr)?;
        let Slot::Live {
            generation,
            waiting,
            ..
        } = slot
        else {
            unreachable!("живой слот — это `Live`");
        };
        if !waiting.is_empty() {
            return Err(CellError::Pending);
        }
        let next = generation.checked_add(1);
        let index = addr.slot() as usize;
        self.slots[index] = match next {
            Some(generation) => {
                self.free.push(addr.slot());
                Slot::Free { generation }
            }
            None => Slot::Retired,
        };
        Ok(())
    }

    pub fn close(&mut self, addr: CellAddr) -> Result<(), CellError> {
        self.begin_close(addr)?;
        self.finish_close(addr)
    }
}

#[derive(Debug)]
struct Owner {
    addr: CellAddr,
    closed: bool,
}

#[derive(Debug, Default)]
pub struct ScopeOwners {
    owners: Vec<Owner>,
}

impl ScopeOwners {
    pub fn own(&mut self, addr: CellAddr) {
        self.owners.push(Owner {
            addr,
            closed: false,
        });
    }

    pub fn move_owner(&mut self, addr: CellAddr) -> CellAddr {
        debug_assert!(
            self.owners
                .iter()
                .any(|owner| owner.addr == addr && !owner.closed),
            "перенос незарегистрированного владельца"
        );
        addr
    }

    pub fn drain(&mut self, addr: CellAddr) -> bool {
        match self.owners.iter_mut().find(|o| o.addr == addr) {
            Some(owner) if !owner.closed => {
                owner.closed = true;
                true
            }
            _ => false,
        }
    }

    pub fn leave(&mut self) -> Vec<CellAddr> {
        let mut live = Vec::new();
        for owner in self.owners.iter_mut().rev() {
            if !owner.closed {
                owner.closed = true;
                live.push(owner.addr);
            }
        }
        self.owners.clear();
        live
    }
}

#[derive(Debug, Default)]
pub struct OwnerStack {
    scopes: Vec<ScopeOwners>,
}

impl OwnerStack {
    pub fn new() -> Self {
        OwnerStack::default()
    }

    pub fn enter(&mut self) {
        self.scopes.push(ScopeOwners::default());
    }

    pub fn own(&mut self, addr: CellAddr) {
        self.current().own(addr);
    }

    pub fn move_owner(&mut self, addr: CellAddr) -> CellAddr {
        self.current().move_owner(addr)
    }

    pub fn drain(&mut self, addr: CellAddr) -> bool {
        for scope in self.scopes.iter_mut().rev() {
            if scope.drain(addr) {
                return true;
            }
        }
        false
    }

    pub fn leave(&mut self) -> Vec<CellAddr> {
        match self.scopes.pop() {
            Some(mut scope) => scope.leave(),
            None => Vec::new(),
        }
    }

    pub fn leave_closing<E>(
        &mut self,
        mut close: impl FnMut(CellAddr) -> Result<(), E>,
    ) -> Result<(), E> {
        let owners = self.leave();
        let mut first = None;
        for addr in owners {
            if let Err(error) = close(addr) {
                if first.is_none() {
                    first = Some(error);
                }
            }
        }
        match first {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    fn current(&mut self) -> &mut ScopeOwners {
        self.scopes.last_mut().expect("владелец вне блока")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Table = CellTable<i32, &'static str>;

    fn table() -> Table {
        Table::new()
    }

    fn close(table: &mut Table, addr: CellAddr) {
        table.close(addr).expect("пустая ячейка закрывается");
    }

    #[test]
    fn address_is_a_slot_and_a_generation() {
        let addr = CellAddr::pack(3, 7);
        assert_eq!(addr.unpack(), (3, 7));
        assert_eq!(addr.slot(), 3);
        assert_eq!(addr.generation(), 7);
        assert_eq!(addr.to_string(), "3:7");
        assert_eq!(format!("{addr:?}"), "CellAddr(3:7)");
        assert_ne!(CellAddr::pack(1, 2), CellAddr::pack(2, 1));
        assert_eq!(CellAddr::default().generation(), 0);
    }

    #[test]
    fn c1_an_unused_owner_closes_once_on_block_exit() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let c = table.create(1);
        owners.own(c);
        assert_eq!(owners.leave(), vec![c]);
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(owners.leave(), Vec::new());
    }

    #[test]
    fn c4_a_move_keeps_the_address_and_one_close() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let owner = table.create(1);
        owners.own(owner);
        let moved = owners.move_owner(owner);
        assert_eq!(moved, owner);
        assert!(table.is_alive(moved));
        assert_eq!(owners.leave(), vec![owner]);
        close(&mut table, owner);
        assert!(!table.is_alive(owner));
    }

    #[test]
    fn c6_two_cells_close_lifo_and_release_their_slots() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let a = table.create(1);
        owners.own(a);
        let b = table.create(2);
        owners.own(b);
        assert_eq!(owners.leave(), vec![b, a]);
        close(&mut table, b);
        close(&mut table, a);
        assert!(!table.is_alive(a));
        assert!(!table.is_alive(b));
        let c = table.create(3);
        assert_eq!(table.slots(), 2);
        assert!(!table.is_alive(a));
        assert!(!table.is_alive(b));
        assert!(table.is_alive(c));
    }

    #[test]
    fn c7_a_thousand_cells_do_not_grow_the_table() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        for _ in 0..1000 {
            owners.enter();
            let c = table.create(0);
            owners.own(c);
            for addr in owners.leave() {
                close(&mut table, addr);
            }
        }
        assert_eq!(table.slots(), 1);
    }

    #[test]
    fn c12_an_early_exit_closes_before_the_block_ends() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        owners.enter();
        let c = table.create(1);
        owners.own(c);
        let early = owners.leave();
        assert_eq!(early, vec![c]);
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(owners.leave(), Vec::new());
    }

    #[test]
    fn c12_a_drained_owner_does_not_close_twice() {
        let mut table = table();
        let mut owners = OwnerStack::new();
        owners.enter();
        let c = table.create(1);
        owners.own(c);
        assert!(owners.drain(c));
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(owners.leave(), Vec::new());
    }

    #[test]
    fn c14_a_branch_without_a_cell_closes_nothing() {
        let mut owners = OwnerStack::new();
        owners.enter();
        assert!(owners.leave().is_empty());
        assert!(!owners.drain(CellAddr::pack(0, 1)));
    }

    #[test]
    fn d5_the_first_fault_during_closing_stays_primary() {
        let mut owners = OwnerStack::new();
        owners.enter();
        let first = CellAddr::pack(0, 1);
        let second = CellAddr::pack(1, 1);
        owners.own(first);
        owners.own(second);
        let mut closed = Vec::new();
        let got: Result<(), &str> = owners.leave_closing(|addr| {
            closed.push(addr);
            if addr == second {
                Err("главная")
            } else {
                Ok(())
            }
        });
        assert_eq!(closed, vec![second, first]);
        assert_eq!(got, Err("главная"));
    }

    #[test]
    fn d6_close_plays_the_queue_before_the_door_shuts() {
        let mut table = table();
        let c = table.create(0);
        table.enqueue(c, "первое").unwrap();
        table.enqueue(c, "второе").unwrap();
        table.begin_close(c).unwrap();
        assert_eq!(table.pop_next(c), Ok(Some("первое")));
        assert_eq!(table.pop_next(c), Ok(Some("второе")));
        table.finish_close(c).unwrap();
        assert!(!table.is_alive(c));
        assert_eq!(table.resolve(c), Err(CellError::Stopped));
    }

    #[test]
    fn d6_the_door_does_not_shut_on_a_full_queue() {
        let mut table = table();
        let c = table.create(0);
        table.enqueue(c, "письмо").unwrap();
        assert_eq!(table.finish_close(c), Err(CellError::Pending));
        assert!(table.is_alive(c));
        assert_eq!(table.pop_next(c), Ok(Some("письмо")));
        close(&mut table, c);
    }

    #[test]
    fn d6_closing_drops_the_state() {
        use std::cell::Cell;
        use std::rc::Rc;

        struct Watched(Rc<Cell<bool>>);
        impl Drop for Watched {
            fn drop(&mut self) {
                self.0.set(true);
            }
        }

        let mut table: CellTable<Watched, ()> = CellTable::new();
        let gone = Rc::new(Cell::new(false));
        let c = table.create(Watched(Rc::clone(&gone)));
        assert!(!gone.get());
        table.close(c).unwrap();
        assert!(gone.get());
    }

    #[test]
    fn e1_a_stopped_address_is_never_read() {
        let mut table = table();
        let c = table.create(1);
        close(&mut table, c);
        assert!(!table.is_alive(c));
        assert_eq!(table.resolve(c), Err(CellError::Stopped));
        let late = table.enqueue(c, "поздно");
        assert_eq!(late, Err(CellError::Stopped));
        assert_eq!(table.pop_next(c), Err(CellError::Stopped));
    }

    #[test]
    fn e2_a_reused_slot_kills_the_old_address() {
        let mut table = table();
        let old = table.create(1);
        close(&mut table, old);
        let new = table.create(2);
        assert_eq!(old.slot(), new.slot());
        assert_eq!(new.generation(), old.generation() + 1);
        assert_ne!(old, new);
        assert_eq!(table.resolve(old), Err(CellError::Stopped));
        assert_eq!(table.resolve(new), Ok(&2));
    }

    #[test]
    fn e3_an_exhausted_generation_retires_the_slot() {
        let mut table = table();
        let first = table.create(1);
        close(&mut table, first);
        table.slots[0] = Slot::Free {
            generation: u32::MAX - 1,
        };
        let last = table.create(2);
        assert_eq!(last.generation(), u32::MAX - 1);
        close(&mut table, last);
        let max = table.create(3);
        assert_eq!(max.generation(), u32::MAX);
        close(&mut table, max);
        assert!(!table.is_alive(max));
        assert_eq!(table.resolve(max), Err(CellError::Stopped));
        let fresh = table.create(4);
        assert_ne!(fresh.slot(), max.slot());
        assert_eq!(table.slots(), 2);
        assert!(table.is_alive(fresh));
    }

    #[test]
    fn e4_messages_keep_the_order_they_came() {
        let mut table = table();
        let c = table.create(0);
        table.enqueue(c, "раз").unwrap();
        table.enqueue(c, "два").unwrap();
        assert_eq!(table.pop_next(c), Ok(Some("раз")));
        assert_eq!(table.pop_next(c), Ok(Some("два")));
        assert_eq!(table.pop_next(c), Ok(None));
    }
}
