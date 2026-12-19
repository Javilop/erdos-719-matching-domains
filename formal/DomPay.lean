import DomBoth

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

def Pay (I : Family α) (m : ℕ) :=
  ∃ L : Family α, Uniform 3 L ∧ L.card ≤ m ∧ Covers I L

variable {m n : ℕ}

omit [DecidableEq α] in
theorem Pay.restrict (h : Pay A m) (sub : B ⊆ A) (le : m ≤ n) : Pay B n := by
  obtain ⟨L,u,c,p⟩ := h
  exact ⟨_,u,c.trans le,fun _ x => p _ (sub x)⟩

theorem Pay.add (u : Pay A m) (v : Pay B n) : Pay (A ∪ B) (m+n) := by
  obtain ⟨L,f,c,a⟩ := u
  obtain ⟨H,g,w,z⟩ := v
  refine ⟨L ∪ H,?_,(card_union_le L H).trans (Nat.add_le_add c w),?_⟩
  · intro U x
    exact (mem_union.mp x).elim (f _) (g _)
  · intro T t
    rcases mem_union.mp t with p|p
    · obtain ⟨R,k,l⟩ := a T p
      exact ⟨R,mem_union_left _ k,l⟩
    obtain ⟨R,k,l⟩ := z T p
    exact ⟨R,mem_union_right _ k,l⟩

omit [DecidableEq α] in
theorem pay_one (sz : X.card = 3) (inc : ∀ T ∈ A, X ⊆ T) : Pay A 1 :=
  ⟨{X},fun _ h => (mem_singleton.mp h).symm ▸ sz, (card_singleton _).le,
    fun _ h => ⟨_,mem_singleton_self _,inc _ h⟩⟩

/-- Charge a second family at no extra price. Every member must
touch at least one double and each double can absorb at most one. -/
theorem prescribe (u : Uniform 4 I)
    (hit : ∀ U ∈ A, ∃ D ∈ I, Touch U D)
    (solo : ∀ D ∈ I, ∀ T ∈ A, ∀ U ∈ A, Touch T D → Touch U D → T = U) :
    Pay (I ∪ A) I.card := by
  classical
  have pick : ∀ D, ∃ R : Finset α, D ∈ I →
      R.card = 3 ∧ R ⊆ D ∧ (∀ T ∈ A, Touch T D → R ⊆ T) := by
    intro D
    by_cases m : D ∈ I
    · by_cases h : ∃ T ∈ A, Touch T D
      · obtain ⟨T,t,v⟩ := h
        obtain ⟨U,sz,c,g⟩ := v.symm.common (u _ m)
        exact ⟨_,fun _ => ⟨sz,c,fun W w t' => solo _ m _ t _ w v t' ▸ g⟩⟩
      push Not at h
      obtain ⟨R,sz,c,-⟩ := (self_touch D).common (u _ m)
      exact ⟨_,fun _ => ⟨sz,c,fun T t a => (h T t a).elim⟩⟩
    exact ⟨∅,fun z => (m z).elim⟩
  choose L g using pick
  refine ⟨I.image L,?_,card_image_le,?_⟩
  · intro U x
    obtain ⟨D,m,rfl⟩ := mem_image.mp x
    exact (g _ m).1
  intro T x
  rcases mem_union.mp x with m|m
  · exact ⟨_,mem_image_of_mem L m,(g _ m).2.1⟩
  obtain ⟨D,r,h⟩ := hit T m
  exact ⟨_,mem_image_of_mem L r,(g _ r).2.2 _ m h⟩

theorem pay_all (u : Uniform 4 I) : Pay I I.card := by
  have h := prescribe (A := ∅) u (by simp) (by simp)
  rwa [union_empty] at h

theorem save_pair (u : Uniform 4 I) (np : ¬ Packed I) :
    ∃ m, Pay I m ∧ m + 1 ≤ I.card := by
  unfold Packed at np
  push Not at np
  obtain ⟨T,g,U,h,t,ne⟩ := np
  obtain ⟨W,sz,a,c⟩ := t.common (u _ g)
  have cost : Pay ({T,U} : Family α) 1 :=
    pay_one sz (by simp [a,c])
  have inc : ({T,U} : Family α) ⊆ I := insert_subset g (singleton_subset_iff.mpr h)
  have p := cost.add (pay_all (I := I \ {T,U}) (fun _ x => u _ (mem_sdiff.mp x).1))
  rw [union_sdiff_of_subset inc] at p
  refine ⟨_,p,?_⟩
  rw [card_sdiff_of_subset inc]
  have z := card_le_card inc
  simp [ne] at z ⊢
  omega

end Sauer.Domains
