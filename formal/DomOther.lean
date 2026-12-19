import DomList

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


/-- The survivor cannot contain the outside core point of the
other domain. -/
theorem Board.Entry.absence (u : b.Entry i Y (insert p Y))
    (v : b.Entry i Y (insert q Y)) (qIn : q ∈ (b.dom i).core)
    (sep : b.Separated) (r : b.Left T) (h : b.Block i T)
    (w : b.Block j T) (ne : i ≠ j) (xj : x ∈ (b.dom j).core) (out : x ∉ T)
    (t : Touch (insert p Y) T) (hp : p ∈ (b.dom i).core)
    (pIn : p ∈ T) : x ∉ insert q Y := by
  let W := (b.dom i).tail T
  have a : b.Inc i W T := ⟨r,h,rfl⟩
  have f := a.comm
  have m := a.pivot w ne xj out
  have avoid := sep.local_single i _ v.single j w.1 (.step r h w) ne _ m
  rw [a.unique_tip hp pIn] at t
  exact opposite_absent f.1 u.inc.comm.1 (u.inc.comm.out qIn)
    (fun z => out (a.sub z)) (remove_tip t.symm (f.out hp) (u.inc.comm.out hp)) avoid

theorem Board.Entry.other_tip (u : b.Entry i Y (insert p Y))
    (v : b.Entry i Y (insert q Y)) (hp : p ∈ (b.dom i).core)
    (hq : q ∈ (b.dom i).core) (ne : p ≠ q)
    (sep : b.Separated) (s : b.Double T)
    (rel : ∀ j, b.Block j T → b.Linked i j)
    (t : Touch (insert p Y) T) :
    b.Block i T ∧ p ∈ T ∧ q ∉ T := by
  obtain ⟨h,pt⟩ := u.single.near v.inc.comm s sep rel t
  have g : b.Inc i ((b.dom i).tail T) T := ⟨s.1,h,rfl⟩
  refine ⟨h,pt,?_⟩
  rw [g.unique_tip hp pt]
  exact fun a => (mem_insert.mp a).elim (Ne.symm ne) (g.comm.out hq)

end Sauer.Domains
