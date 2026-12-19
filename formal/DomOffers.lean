import DomTwoTips

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a b : α} {F C L A B I : Family α}

def Deck.row (d : Deck α) (e : Finset α) := d.core ∪ e
def Deck.lift (d : Deck α) (M : Family α) := M.image d.row
def Deck.vertexFace (d : Deck α) (v : α) := insert v d.core
def Deck.initial (d : Deck α) := (d.chosen.biUnion id).image d.vertexFace

def Deck.Uses (d : Deck α) (T : Finset α) : Prop :=
  ∀ M ∈ d.offers, ∃ e ∈ M, Touch T (d.row e)
def Deck.tail (d : Deck α) (T : Finset α) := T \ d.core
def Deck.Option (d : Deck α) (R : Finset α) : Prop :=
  ∃ M ∈ d.offers, ∃ e ∈ M, R = d.row e

variable {d : Deck α}

theorem Deck.card_row (m : A ∈ d.offers) (e : E ∈ A) : (d.row E).card = 4 := by
  rw [row, card_union_of_disjoint (d.outside _ m _ e), d.two, d.sizes _ m _ e]

theorem Deck.Option.size (h : d.Option R) : R.card = 4 := by
  obtain ⟨_,m,_,e,rfl⟩ := h
  exact Deck.card_row m e

theorem Deck.Option.core_sub (h : d.Option R) : d.core ⊆ R := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact subset_union_left

theorem Deck.tail_row (m : A ∈ d.offers) (e : E ∈ A) : d.tail (d.row E) = E := by
  ext x
  simp only [tail,row,mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2, fun h =>
    ⟨.inr h,fun u => disjoint_left.mp (d.outside _ m _ e) u h⟩⟩

theorem Deck.lift_size (m : A ∈ d.offers) : (d.lift A).card = d.chosen.card := by
  rw [lift, card_image_of_injOn, d.same _ m]
  intro X x Y y h
  have q := congrArg d.tail h
  rwa [Deck.tail_row m x,Deck.tail_row m y] at q

theorem Deck.lift_pack (m : A ∈ d.offers) : Packed (d.lift A) := by
  intro X x Y y t
  obtain ⟨e,u,rfl⟩ := mem_image.mp x
  obtain ⟨f,v,rfl⟩ := mem_image.mp y
  by_cases ne : e = f
  · rw [ne]
  have z : e ⊆ d.row e \ d.row f := by
    intro a ai
    refine mem_sdiff.mpr ⟨mem_union_right _ ai, fun b => ?_⟩
    rcases mem_union.mp b with l|r
    · exact disjoint_left.mp (d.outside _ m _ u) l ai
    exact disjoint_left.mp (d.matching _ m _ u _ v ne) ai r
  have h := (card_le_card z).trans t.1
  rw [d.sizes _ m _ u] at h
  omega

theorem Deck.initial_cost (d : Deck α) :
    Uniform 3 d.initial ∧ d.initial.card ≤ 2 * d.chosen.card := by
  constructor
  · intro X h
    obtain ⟨a,g,rfl⟩ := mem_image.mp h
    obtain ⟨e,m,l⟩ := mem_biUnion.mp g
    have out : a ∉ d.core := fun u => disjoint_left.mp (d.outside _ d.chosen_mem _ m) u l
    rw [vertexFace,card_insert_of_notMem out,d.two]
  apply card_image_le.trans
  rw [mul_comm]
  exact card_biUnion_le.trans
    ((sum_congr rfl fun e m => d.sizes _ d.chosen_mem e m).trans
      (by rw [sum_const, smul_eq_mul])).le

end Sauer.Domains
