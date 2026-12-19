import DomSlot

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


/-- Section 7. Both discarded entries touch the same double. If the
survivors touch, the two end triples must coincide. Saturation below
is used only when both end lists lie in the same domain. -/
theorem Board.last_collision
    {S D : Finset α}
    (sep : b.Separated) (pack : Packed I) (dIn : D ∈ I) (dou : b.Double D)
    (ey : b.Entry i Y T) (fy : b.Entry i Y U) (ne : T ≠ U)
    (ez : b.Entry j Z V) (fz : b.Entry j Z S) (diff : V ≠ S)
    (ty : Touch T D) (tz : Touch V D) (uv : Touch U S)
    (clear : ∀ R ∈ I, ¬Touch R U)
    (same : ∀ l, b.Block l D → b.Linked i l)
    (same' : ∀ l, b.Block l D → b.Linked j l)
    (sy : b.Slot C i Y) (sz : b.Slot C j Z)
    (ds : ∀ l, b.Block l D → b.Slot C l ((b.dom l).tail D))
    (full : ∀ W, b.Slot C i W → W ≠ Y → W ≠ Z →
      ∃ R ∈ I, b.Inc i W R) : Y = Z := by
  obtain ⟨p,hp,q,hq,pq,rfl,rfl⟩ := ey.find_tip fy ne
  obtain ⟨u,hu,v,hv,un,rfl,rfl⟩ := ez.find_tip fz diff
  obtain ⟨bi,pD,qD⟩ := ey.other_tip fy hp hq pq sep dou same ty
  obtain ⟨bj,uD,vD⟩ := ez.other_tip fz hu hv un sep dou same' tz
  by_cases eq : i = j
  · subst j
    let H := (b.dom i).tail D
    have d : b.Inc i H D := ⟨dou.1,bi,rfl⟩
    have deq := d.unique_tip hp pD
    have pu : u = p := by
      rw [deq] at uD
      exact (mem_insert.mp uD).resolve_right (d.comm.out hu)
    subst u
    have vq := (Deck.tips hp hq pq hv).resolve_left un.symm
    subst v
    have xy : H ≠ Y := by
      intro g
      have mt : b.Inc i Y D := g ▸ d
      have f := Board.exclusive sep mt ey.inc dou
      exact (f ▸ dou : b.Double (insert p Y)).not_single ey.single
    have xz : H ≠ Z := by
      intro g
      have mt : b.Inc i Z D := g ▸ d
      have f := Board.exclusive sep mt ez.inc dou
      exact (f ▸ dou : b.Double (insert p Z)).not_single ez.single
    by_contra yz
    have st : b.Slot C i H := ds _ bi
    apply Deck.collision_same d.comm sy.force sz.force xy xz yz hp hq pq
      (deq ▸ dIn) pack (deq ▸ ty.symm) (deq ▸ tz.symm) uv clear
    intro W fw wy wz h
    obtain ⟨R,a,r⟩ := full _ (st.combine sy sz fw h) wy wz
    obtain ⟨x,g,-,-,-,rfl,-⟩ := r.data
    exact ⟨_,g,a⟩
  have n₁ := ey.absence fy hq sep dou.1 bi bj eq hv vD ty hp pD
  have n₂ := ez.absence fz hv sep dou.1 bj bi (Ne.symm eq) hq qD tz hu uD
  exact tips_force_equal uv (sy.force.out hq) (sz.force.out hv) n₁ n₂

end Sauer.Domains
