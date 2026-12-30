import MachineRows
import MachineDTDS
set_option autoImplicit false

namespace Foundations.Machine
open Tableau Tableau.Bound
variable {I Q A : Type}

/-- Enumerate a transition table once, at compile time. -/
def table [Enum I] [DecidableEq I] [Enum Q] (M : TM I Q) :=
  Enum.cross (fun q v => ((q,v),M.halt q,M.delta q v)) Enum.vals Enum.vals

theorem tabulated [Enum I] [DecidableEq I] [Enum Q] (M : TM I Q) (q : Q) (v : View I) :
    ((q,v),M.halt q,M.delta q v) ∈ table M :=
  Enum.cross_mem (fun q v => ((q,v),M.halt q,M.delta q v)) (Enum.all _) (Enum.all _)

theorem option_count [Enum A] : size (Option A) = size A + 1 := by
  change (none::(Enum.vals (A:=A)).map some).length = _
  rw [List.length_cons,List.length_map];rfl

theorem observations [Enum I] [DecidableEq I] : size (View I) = 3 ^ size I := by
  unfold View
  rw [functions];rfl

theorem table_size [Enum I] [DecidableEq I] [Enum Q] (M : TM I Q) :
    (table M).length = size Q * 3 ^ size I := by
  rw [table,Enum.cross_length,← observations];rfl

namespace Cmd

def nodes : Cmd I → Nat
  | .act _ => 1
  | .seq p q | .branch _ p q => p.nodes + q.nodes + 1
  | .loop _ p => p.nodes + 1

theorem sites_count (p : Cmd I) (r : Code I) : (p.sites r).length = p.nodes := by
  induction p generalizing r <;> simp [sites,nodes, *]

theorem members_count (l : List A) : (members l).vals.length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [members,ih]

theorem pc_count (p : Cmd I) : size p.PC = p.nodes+1 := by
  change (members (([] : Code I)::p.sites [])).vals.length = _
  rw [members_count,List.length_cons,sites_count]

theorem controls [Enum I] [DecidableEq I] (p : Cmd I) :
    size (Stacks.Control I p.PC) = (p.nodes+1)*(3^size I+1) := by
  unfold Stacks.Control
  rw [product,pc_count,option_count,observations]

theorem machine_size [Enum I] [DecidableEq I] (p : Cmd I) :
    (table p.machine).length = (p.nodes+1)*(3^size I+1)*3^size I := by
  rw [table_size,controls]

end Cmd

theorem tape_count [Enum I] : size (Sweep.Reg I) = size I+8 := by
  change (Sweep.Reg.clock::.old::.src::.hist::.tmp::.dst::.query::.ans::
    (Enum.vals (A := I)).map Sweep.Reg.aux).length = _
  simp only [List.length_cons,List.length_map,size]

theorem lookup_size : size Fetch.Reg = 6 ∧ Fetch.lookup.nodes = 17 := by decide

theorem row_size : size (Sweep.Reg Fetch.Reg) = 14 ∧ Rows.program.nodes = 44 := by decide

theorem search_size [Enum I] : size (Sweep.Reg (Option I)) = size I+9 := by
  rw [tape_count,option_count]

theorem search_nodes (p : Cmd (Sweep.Reg (Option I))) :
    (Sweep.solve p DTDS.root).nodes = p.nodes + 81 := by
  simp only [Sweep.solve,Sweep.rounds,Sweep.seed,Sweep.countAll,Sweep.countKey,Sweep.bar,
    Sweep.restore,Sweep.cycle,Sweep.tick,Sweep.sieve,Sweep.forward,Sweep.next,Sweep.readKey,
    Sweep.toQuery,Sweep.send,Sweep.endKey,Sweep.clear,Sweep.swap,Sweep.finish,Sweep.eraseSource,
    Sweep.moveOld,DTDS.root,Sweep.output,Cmd.nodes]
  omega

end Foundations.Machine
