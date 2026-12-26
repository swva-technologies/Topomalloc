-- SPDX-License-Identifier: MIT
import Cada.Core.PoolClose

/-!
# Slot pool: calls with a ticket

A ticket is two words: the name of a pool and a handle. Each call here compares the first
with the pool's own name, in word 4, and only then does what the call with the handle does.
A ticket with another name is answered as a stale handle is.
-/

namespace Cada.Core.Pool

/-- Finds the slot a ticket names. -/
@[export cada_pool_resolve_ticket]
def resolveTicket (p : Pool) (name h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  if p.mem.get 4 (by simp; omega) = name then resolve p h else p.status 2

/-- Gives back the slot a ticket names. -/
@[export cada_pool_release_ticket]
def releaseTicket (p : Pool) (name h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  if p.mem.get 4 (by simp; omega) = name then releaseHandle p h else p.status 2

/-- Ends a ticket and keeps its slot out of use. -/
@[export cada_pool_close_ticket]
def closeTicket (p : Pool) (name h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  if p.mem.get 4 (by simp; omega) = name then close p h else p.status 2

/-- Lets the slot that was closed under a ticket be handed out again. -/
@[export cada_pool_reuse_ticket]
def reuseTicket (p : Pool) (name h : UInt64) : Pool :=
  have hs := p.wf.index.size_gt
  if p.mem.get 4 (by simp; omega) = name then reuse p h else p.status 2

end Cada.Core.Pool
