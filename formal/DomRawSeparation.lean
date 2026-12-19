import DomRawPaths

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains.Paper
variable {α ι : Type*} [DecidableEq α] [Fintype ι]
variable {F C L A B : Family α} {K V : ι → Finset α} {G M : ι → Family α}
variable {O : ι → List (Family α)} {k : ι → ℕ}
variable {i j l : ι} {T U E D X Y : Finset α}

theorem Data.friends (d : Data F K V G O M k) (s : T ∈ F) (e : E ∈ G i) :
    Touch T ((d.board.dom i).row E) ↔ shares T (K i ∪ E) :=
  shared_face (d.sizes _ s) (d.sizes _ (d.valid _ _ e))

theorem Data.separation_iff (d : Data F K V G O M k) :
    d.board.Separated ↔ separation F K G O M := by
  constructor
  · intro s
    constructor
    · intro T i u j r n e h y
      have l := d.solo.mpr u
      exact s.local_single _ _ l j (mem_univ _) (d.paths.mpr r) n _
        (d.rows.mpr ⟨e,h,rfl⟩) ((d.friends u.1.1 h).mpr y)
    intro T i u U j v r n l z
    have q : ¬Touch T U := fun t => n ((shared_face (d.sizes _ u.1.1) (d.sizes _ v.1.1)).mp t)
    obtain ⟨B,h,w⟩ := s.other _ _ (d.solo.mpr u) _ _ (d.solo.mpr v) (d.paths.mpr r) q l
      (mem_univ _) (fun y => z (d.paths.mp y))
    have m : B ∈ O l := List.mem_toFinset.mp h
    refine ⟨B,m,?_⟩
    intro e x
    have y := (d.listed _ _ m).1 x
    exact ⟨fun a => (w _ x).1 ((d.friends u.1.1 y).mpr a),
      fun a => (w _ x).2 ((d.friends v.1.1 y).mpr a)⟩
  intro s
  constructor
  · intro i T m j _ r n X x
    obtain ⟨e,h,rfl⟩ := d.rows.mp x
    exact fun y => s.1 _ _ (d.solo.mp m) _ (d.paths.mp r) n _ h ((d.friends m.1.1 h).mp y)
  intro i T u j U v r n l _ z
  have q : ¬shares T U := fun t => n ((shared_face (d.sizes _ u.1.1) (d.sizes _ v.1.1)).mpr t)
  obtain ⟨B,h,w⟩ := s.2 _ _ (d.solo.mp u) _ _ (d.solo.mp v) (d.paths.mp r) q l
    (fun y => z (d.paths.mpr y))
  refine ⟨B,List.mem_toFinset.mpr h,?_⟩
  intro e x
  have y := (d.listed _ _ h).1 x
  exact ⟨fun a => (w _ x).1 ((d.friends u.1.1 y).mp a),
    fun a => (w _ x).2 ((d.friends v.1.1 y).mp a)⟩

end Sauer.Domains.Paper
