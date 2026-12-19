import DomHigher

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}

open scoped Classical
variable {r s : ι × Finset α}


/-- The immediate sufficient test at the end of section 2. -/
theorem Board.strong_test (b : Board α ι)
    (test : ∀ T, b.Left T → ∀ i ∈ b.active, ∀ U, (b.dom i).Option U →
      Touch T U → (b.dom i).Uses T) : b.Separated := by
  constructor
  · intro i T h j m _ ne U u t
    exact ne (h.2.2 _ ⟨m,test _ h.1 _ m _ u t⟩).symm
  intro i T g j U h w _ l v n
  refine ⟨_,(b.dom l).chosen_mem,?_⟩
  intro e m
  have q : (b.dom l).Option ((b.dom l).row e) := ⟨_,(b.dom l).chosen_mem,_,m,rfl⟩
  constructor
  · intro y
    have eq := g.2.2 l ⟨v,test _ g.1 _ v _ q y⟩
    exact n (eq.symm ▸ Board.Linked.refl i)
  intro y
  have eq := h.2.2 l ⟨v,test _ h.1 _ v _ q y⟩
  exact n (eq.symm ▸ w)

/-- Touch as the common-face relation in the text. -/
theorem shared_face (u : U.card = 4) (v : V.card = 4) :
    Touch U V ↔ ∃ T : Finset α, T.card = 3 ∧ T ⊆ U ∧ T ⊆ V := by
  constructor
  · exact fun h => h.common u
  rintro ⟨T,m,x,y⟩
  exact touching_face (u.trans v.symm) (by rw [u,m]) x y

/-- Literal alternative in numbers of four-sets and triples. -/
theorem matching_domains_literal (b : Board α ι)
    (h : (∀ T, b.Left T → ∃ i, b.Block i T) → b.Separated) :
    (∃ P ⊆ b.fam, P.card = (∑ i ∈ b.active, (b.dom i).chosen.card) + 1 ∧
      ∀ U ∈ P, ∀ V ∈ P, U ≠ V → ∀ T : Finset α, T.card = 3 → T ⊆ U → ¬T ⊆ V) ∨
    (∃ L : Family α,
      (∀ X ∈ L, X.card = 3) ∧ L.card ≤ 3 * (∑ i ∈ b.active, (b.dom i).chosen.card) ∧
      ∀ T ∈ b.fam, ∃ X ∈ L, X ⊆ T) := by
  rcases alternative b h with ⟨P,u,v,w⟩|pay
  · left
    refine ⟨P,u,w,?_⟩
    intro U a V c ne T m x y
    exact ne (v _ a _ c ((shared_face (b.sizes _ (u a)) (b.sizes _ (u c))).mpr ⟨T,m,x,y⟩))
  exact .inr pay

theorem at_maximum (sep : b.Separated) (m : MaximalSize b.fam C)
    (n : C.card = b.cost) :
    ∃ L : Family α, Uniform 3 L ∧ L.card ≤ 3 * C.card ∧ Covers b.fam L := by
  have h : b.Held := fun _ a v => (m.2.2 _ a v).trans n.le
  rw [n]
  exact h.cover sep

end Sauer.Domains
