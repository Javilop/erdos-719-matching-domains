import DomAbsorb

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


def Board.options (b : Board α ι) (i : ι) : Finset (Family α) :=
  (b.dom i).offers.image (b.dom i).lift

def Board.chosen (b : Board α ι) (i : ι) :=
  (b.dom i).lift (b.dom i).chosen

def Board.rows (b : Board α ι) := b.active.biUnion b.chosen
def Board.weight (b : Board α ι) (i : ι) := (b.dom i).chosen.card

theorem Board.choice (b : Board α ι) (i : ι) : b.chosen i ∈ b.options i :=
  mem_image_of_mem _ (b.dom i).chosen_mem

theorem Board.row_chosen (h : R ∈ b.chosen i) :
    ∃ e ∈ (b.dom i).chosen, R = (b.dom i).row e := by
  obtain ⟨e,g,rfl⟩ := mem_image.mp h
  exact ⟨_,g,rfl⟩

theorem Board.option_row (u : A ∈ b.options i) (h : R ∈ A) :
    (b.dom i).Option R := by
  obtain ⟨M,m,rfl⟩ := mem_image.mp u
  obtain ⟨e,g,rfl⟩ := mem_image.mp h
  exact ⟨_,m,_,g,rfl⟩

theorem Board.main_row (h : R ∈ b.chosen i) : (b.dom i).Option R :=
  Board.option_row (b.choice i) h

theorem Board.disjoint_offers (u : i ∈ b.active) (v : j ∈ b.active) (ne : i ≠ j)
    (a : A ∈ b.options i) (c : B ∈ b.options j) : Apart A B :=
  fun _ x _ y => b.apart _ u _ v ne _ (Board.option_row a x) _ (Board.option_row c y)

theorem Board.only (u : i ∈ b.active) (v : j ∈ b.active)
    (a : R ∈ b.chosen i) (c : R ∈ b.chosen j) : i = j :=
  Classical.byContradiction fun ne =>
    b.apart _ u _ v ne _ (Board.main_row a) _ (Board.main_row c) (self_touch _)

theorem Board.valid_option (u : i ∈ b.active) (h : A ∈ b.options i) :
    A ⊆ b.fam ∧ Packed A ∧ A.card = b.weight i := by
  refine ⟨fun _ a => b.valid _ u _ (Board.option_row h a),?_⟩
  obtain ⟨M,m,rfl⟩ := mem_image.mp h
  exact ⟨Deck.lift_pack m,Deck.lift_size m⟩

theorem Board.plan (b : Board α ι) :
    b.rows ⊆ b.fam ∧ Packed b.rows ∧ b.rows.card = b.cost := by
  classical
  obtain ⟨u,v,w⟩ := many_rows (s := b.active) (F := b.fam) b.chosen
    (fun i a => (Board.valid_option a (b.choice i)).1)
    (fun i a => (Board.valid_option a (b.choice i)).2.1)
    (fun i a j c ne => Board.disjoint_offers a c ne (b.choice i) (b.choice j))
  exact ⟨u,v,w.trans (sum_congr rfl fun i a => (Board.valid_option a (b.choice i)).2.2)⟩

def Board.Held (b : Board α ι) := ∀ M ⊆ b.fam, Packed M → M.card ≤ b.cost

theorem Board.Held.regions (h : b.Held) :
    Regions b.fam b.rows b.active b.options b.weight := by
  obtain ⟨u,v,w⟩ := b.plan
  exact ⟨⟨u,v,fun M m p => (h M m p).trans w.ge⟩,w,
    fun i _ => ⟨_,b.choice i⟩,fun _ a _ z => Board.valid_option a z,
    fun _ a _ z ne _ c _ f => Board.disjoint_offers a z ne c f⟩

theorem Board.Held.blocked (h : b.Held) (m : T ∈ b.fam) : ∃ i, b.Block i T := by
  classical
  obtain ⟨i,u,v⟩ := h.regions.hit m
  refine ⟨i,u,?_⟩
  intro M g
  obtain ⟨U,l,w⟩ := v _ (mem_image_of_mem _ g)
  obtain ⟨e,p,rfl⟩ := mem_image.mp l
  exact ⟨e,p,w⟩

end Sauer.Domains
