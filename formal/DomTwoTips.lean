import DomCircuit

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a b : α} {F C L A B I : Family α}

variable {d : Deck α}

omit [DecidableEq α] in
theorem Deck.Force.out (x : d.Force X) (pIn : p ∈ d.core) : p ∉ X :=
  fun h => disjoint_left.mp x.2.1 pIn h

theorem Deck.tips (pIn : p ∈ d.core) (qIn : q ∈ d.core) (ne : p ≠ q)
    (zIn : z ∈ d.core) : z = p ∨ z = q :=
  (repeat_three d.two.le zIn pIn qIn).imp_right fun h => h.resolve_right ne

/-- Last collision, two end lists from the same domain. The
saturation hypothesis follows from equality in the slot count. -/
theorem Deck.collision_same
    (x : d.Force X) (y : d.Force Y) (z : d.Force Z)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (hp : p ∈ d.core) (hq : q ∈ d.core) (ne : p ≠ q)
    (sx : insert p X ∈ I) (packed : Packed I)
    (t : Touch (insert p X) (insert p Y)) (u : Touch (insert p X) (insert p Z))
    (v : Touch (insert q Y) (insert q Z))
    (clear : ∀ D ∈ I, ¬ Touch D (insert q Y))
    (full : ∀ W, d.Force W → W ≠ Y → W ≠ Z →
      (∃ e ∈ d.chosen, e ⊆ W ∧ (e ⊆ X ∨ e ⊆ Y ∨ e ⊆ Z)) →
      ∃ r ∈ d.core, insert r W ∈ I) : False := by
  obtain ⟨W,w,wx,wy,wz,tx,ty,-,hit⟩ :=
    Deck.fourth x y z xy xz yz (remove_tip t (x.out hp) (y.out hp))
      (remove_tip u (x.out hp) (z.out hp)) (remove_tip v (y.out hq) (z.out hq))
  obtain ⟨r,rIn,m⟩ := full _ w wy wz hit
  rcases Deck.tips hp hq ne rIn with rfl|rfl
  · have eq := congrArg (fun V : Finset α => V.erase r)
      (packed _ m _ sx (insert_touch tx r))
    simp [w.out rIn,x.out rIn] at eq
    exact wx eq
  · exact clear _ m (insert_touch ty r)

/-- If the opposite domain has a row X+b, a surviving end q+Y
touching its own position in two outside vertices cannot contain b. -/
theorem opposite_absent (x : X.card = 3) (y : Y.card = 3) (yq : q ∉ Y)
    (n : b ∉ X) (t : Touch X Y) (v : ¬ Touch (insert q Y) (insert b X)) :
    b ∉ insert q Y := by
  intro h
  rcases mem_insert.mp h with rfl|u
  · exact v (insert_touch t.symm _)
  have incl : Y ⊆ insert b X := by
    intro a ha
    by_cases eq : a = b
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (t.symm.keep u n ha eq)
  exact v (touching_face (by rw [card_insert_of_notMem yq,card_insert_of_notMem n,x,y])
    (by rw [card_insert_of_notMem yq]) (subset_insert ..) incl)

/-- The different-domain collision disappears because each survivor
misses the other outside point. -/
theorem tips_force_equal (t : Touch (insert p Y) (insert q Z))
    (pY : p ∉ Y) (qZ : q ∉ Z) (v : q ∉ insert p Y) (w : p ∉ insert q Z) : Y = Z := by
  apply Subset.antisymm
  · intro a ha
    have ne : a ≠ p := fun e => pY (e ▸ ha)
    have m := t.keep (mem_insert_self ..) w (mem_insert_of_mem ha) ne
    exact (mem_insert.mp m).resolve_left fun e => v (e ▸ mem_insert_of_mem ha)
  · intro a ha
    have ne : a ≠ q := fun e => qZ (e ▸ ha)
    have m := t.symm.keep (mem_insert_self ..) v (mem_insert_of_mem ha) ne
    exact (mem_insert.mp m).resolve_left fun e => w (e ▸ mem_insert_of_mem ha)

end Sauer.Domains
