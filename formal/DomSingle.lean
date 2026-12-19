import DomTheorem

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {M : Family α}

structure Common (K : Finset α) (F M : Family α) : Prop where
  size : K.card = 2
  uniform : Uniform 4 F
  optimum : MaximalSize F M
  fixed : ∀ U ∈ M, K ⊆ U

theorem Common.tail (h : Common K F M) (u : U ∈ M) : (U \ K).card = 2 := by
  rw [card_sdiff_of_subset (h.fixed _ u),h.uniform _ (h.optimum.1 u),h.size]

theorem Common.forced (h : Common K F M) (u : U ∈ M) (t : Touch U T)
    (miss : ¬K ⊆ T) : U \ K ⊆ T := by
  obtain ⟨x,g,n⟩ := not_subset.mp miss
  intro y m
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  exact t.keep (h.fixed _ u g) n a (fun eq => b (eq.symm ▸ g))

theorem Common.private_of (h : Common K F M)
    (v : T ∈ F) (miss : ¬K ⊆ T) (u : U ∈ M) (t : Touch U T) :
    Private M F U T := by
  refine ⟨v,fun m => miss (h.fixed T m),t,?_⟩
  intro V m w
  have dis : Disjoint (V \ K) (U \ K) ∨ V = U := by
    by_cases ne : V = U
    · exact .inr ne
    left
    refine disjoint_left.mpr ?_
    intro x g f
    obtain ⟨xv,n⟩ := mem_sdiff.mp g
    apply ne
    apply h.optimum.2.1 V m U u
    exact touching_face
      ((h.uniform _ (h.optimum.1 m)).trans (h.uniform _ (h.optimum.1 u)).symm)
      (by rw [card_insert_of_notMem n,h.size,h.uniform _ (h.optimum.1 m)])
      (insert_subset xv (h.fixed _ m)) (insert_subset (mem_sdiff.mp f).1 (h.fixed _ u))
  rcases dis with ds|eq
  · have eq := eq_of_subset_of_card_le (union_subset (h.forced m w miss) (h.forced u t miss))
      (by rw [card_union_of_disjoint ds,h.tail m,h.tail u,h.uniform _ v])
    have ns : K ⊆ T := by
      intro y ky
      by_contra out
      obtain ⟨x,kx,ne⟩ : ∃ x ∈ K, x ≠ y := by
        by_contra! deny
        have z := card_le_card (show K ⊆ {y} from fun a l => mem_singleton.mpr (deny a l))
        rw [h.size,card_singleton] at z
        omega
      have xt := t.keep (h.fixed _ u ky) out (h.fixed _ u kx) ne
      rw [← eq] at xt
      rcases mem_union.mp xt with z|z <;> exact (mem_sdiff.mp z).2 kx
    exact (miss ns).elim
  exact eq

theorem Common.outside (h : Common K F M) (u : U ∈ M)
    (x : p ∈ K) (m : Private M F U T) (pT : p ∉ T)
    (k : Private M F U V) (pV : p ∈ V) :
    ∃ z, z ∉ U ∧ ∀ W, Private M F U W → z ∈ W := by
  obtain ⟨z,zt,no⟩ := vanish
    ((h.uniform _ m.mem).trans (h.uniform _ (h.optimum.1 u)).symm)
    (fun eq => m.out (eq.symm ▸ u))
  obtain ⟨q,qu,qv⟩ := vanish
    ((h.uniform _ (h.optimum.1 u)).trans (h.uniform _ k.mem).symm)
    (fun eq => k.out (eq ▸ u))
  have many : 2 ≤ (marks M F U).card :=
    one_lt_card.mpr ⟨p,marked.mpr ⟨h.fixed _ u x,T,m,pT⟩,q,marked.mpr ⟨qu,V,k,qv⟩,
      fun eq => qv (eq ▸ pV)⟩
  refine ⟨z,no,?_⟩
  intro W w
  by_cases pw : p ∈ W
  · by_contra zz
    have inc : W ⊆ insert p T := by
        intro a c
        by_cases e : a = p
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem ((w.meet h.optimum u m).keep pw pT c e)
    have subs : W ⊆ U := by
        intro a c
        rcases mem_insert.mp (inc c) with e|g
        · exact e.symm ▸ h.fixed _ u x
        by_contra y
        exact zz ((m.hit.symm.unique g y zt no) ▸ c)
    exact w.out ((eq_of_subset_of_card_le subs
        ((h.uniform _ (h.optimum.1 u)).trans (h.uniform _ w.mem).symm).le).symm ▸ u)
  rw [w.unique h.optimum u m h.uniform many (h.fixed _ u x) pw pT]
  exact zt

end Sauer.Domains
