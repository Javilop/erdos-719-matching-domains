import DomEnds

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


theorem Board.Path.prescriptions (h : b.Path I C i Y j Z) (pk : Packed I) (ne : Y ≠ Z)
    (a : b.Roster A i Y) (c : b.Roster B j Z)
    (x : ∀ T ∈ remain I A, ∀ U ∈ remain I B, Touch T U)
    (u : (remain I A).Nonempty) (v : (remain I B).Nonempty) :
    Pay (I ∪ ((A ∪ B) \ (remain I A ∪ remain I B))) I.card := by
  apply prescribe h.uniform
  · intro T t
    obtain ⟨m,n⟩ := mem_sdiff.mp t
    by_contra! deny
    apply n
    exact (mem_union.mp m).elim (fun z => mem_union_left _ (remains.mpr ⟨z,deny⟩))
      (fun z => mem_union_right _ (remains.mpr ⟨z,deny⟩))
  · intro D g T t U w td ud
    rcases mem_union.mp (mem_sdiff.mp t).1 with l|l <;>
      rcases mem_union.mp (mem_sdiff.mp w).1 with r|r
    · exact (a _ l).same_tip (a _ r) h.sep (h.isDouble _ g) (h.together _ g) td ud
    · exact (h.crosses pk ne a c x u v g l r td ud).elim
    · exact (h.crosses pk ne a c x u v g r l ud td).elim
    exact (c _ l).same_tip (c _ r) h.sep (h.isDouble _ g) (h.together' _ g) td ud

/-- Sections 5 to 7, given the slot counts and the exchange test. -/
theorem Board.Path.pay (h : b.Path I C i Y j Z)
    (a : b.Roster A i Y) (c : b.Roster B j Z)
    (x : Packed I → ∀ T ∈ remain I A, ∀ U ∈ remain I B, Touch T U) :
    Pay (I ∪ A ∪ B) (I.card+1) := by
  have p := pay_one (A := A) h.left.force.1 (fun _ m => (a _ m).inc.sub)
  have q := pay_one (A := B) h.right.force.1 (fun _ m => (c _ m).inc.sub)
  by_cases pk : Packed I
  case neg =>
    obtain ⟨m,t,k⟩ := save_pair h.uniform pk
    exact ((t.add p).add q).restrict Subset.rfl (by omega)
  by_cases ne : Y = Z
  · subst Z
    rw [union_assoc]
    exact (pay_all h.uniform).add (pay_one h.left.force.1 fun _ u =>
      (mem_union.mp u).elim (fun v => (a _ v).inc.sub) (fun v => (c _ v).inc.sub))
  by_cases u : (remain I A).Nonempty
  case neg => exact (Board.absorb h.sep h.isDouble h.together a u).add q
  by_cases v : (remain I B).Nonempty
  case neg =>
    rw [union_right_comm]
    exact (Board.absorb h.sep h.isDouble h.together' c v).add p
  obtain ⟨R,sz,w,y⟩ := Board.common_ends u v (fun _ m => a _ (remains.mp m).1)
    (fun _ m => c _ (remains.mp m).1) (x pk)
  have z : Pay (remain I A ∪ remain I B) 1 :=
    pay_one sz (fun _ m => (mem_union.mp m).elim (w _) (y _))
  apply ((h.prescriptions pk ne a c (x pk) u v).add z).restrict _ le_rfl
  rw [union_assoc]
  intro T t
  rcases mem_union.mp t with m|m
  · exact mem_union_left _ (mem_union_left _ m)
  by_cases l : T ∈ remain I A ∪ remain I B
  · exact mem_union_right _ l
  exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨m,l⟩))

end Sauer.Domains
