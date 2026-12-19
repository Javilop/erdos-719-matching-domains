import DomAtoms

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Domains
open Sauer.Products
variable {α ι : Type*} [DecidableEq α]
variable {X Y Z T U V W P Q R E K : Finset α} {x y z p q a : α} {F C L A B I : Family α}

variable {b : Board α ι} {i j l : ι} {d : Deck α}


open scoped Classical in
def Board.innerEdges (b : Board α ι) (C A : Family α) :=
  (b.doubles C).filter fun D => ∀ R ∈ C, Touch D R → R ∈ A

theorem Board.inner_mem : T ∈ b.innerEdges C A ↔
    T ∈ b.doubles C ∧ ∀ R ∈ C, Touch T R → R ∈ A := by
  classical
  exact mem_filter

theorem Board.Atom.cross (h : b.Atom C) (a : A ⊆ C) (n : A.Nonempty) (ne : A ≠ C) :
    ∃ D ∈ b.doubles C, ∃ R ∈ A, ∃ U ∈ C, U ∉ A ∧ Touch D R ∧ Touch D U := by
  by_contra! deny
  apply ne
  apply h.minimal A a n
  refine ⟨a.trans h.rows,?_⟩
  intro D d R r t U u v
  have g : D ∈ b.doubles C := Board.double_mem.mpr ⟨d,R,a r,t⟩
  have m := h.closed _ d _ (a r) t _ u v
  exact Classical.byContradiction fun out => deny D g R r U m out t v

theorem Board.Atom.extend (h : b.Atom C) (a : A ⊆ C) (n : A.Nonempty) (ne : A ≠ C) :
    ∃ U ∈ C, U ∉ A ∧ (b.innerEdges C A).card < (b.innerEdges C (insert U A)).card := by
  obtain ⟨D,g,R,r,U,u,m,t,v⟩ := h.cross a n ne
  refine ⟨_,u,m,card_lt_card ⟨?_,?_⟩⟩
  · intro X l
    obtain ⟨d,p⟩ := Board.inner_mem.mp l
    exact Board.inner_mem.mpr ⟨d,fun _ x q => mem_insert_of_mem (p _ x q)⟩
  intro inv
  have dn : D ∈ b.innerEdges C (insert U A) := by
    refine Board.inner_mem.mpr ⟨g,?_⟩
    intro W w p
    rcases (Board.double_at g).endpoints (h.rows (a r)) (h.rows u) (h.rows w)
        t v p with eq|eq|eq
    · exact (m (eq ▸ r)).elim
    · exact mem_insert_of_mem (eq ▸ r)
    exact mem_insert.mpr (.inl eq.symm)
  exact m ((Board.inner_mem.mp (inv dn)).2 _ u v)

/-- Every connected part has at least as many doubles as vertices
minus one. The argument works with parallel doubles. -/
theorem Board.Atom.count (h : b.Atom C) : C.card ≤ (b.doubles C).card + 1 := by
  classical
  rcases C.eq_empty_or_nonempty with z|n
  · simp [z]
  let S := C.powerset.filter fun A => A.Nonempty ∧ A.card ≤ (b.innerEdges C A).card + 1
  have s : S.Nonempty := by
    obtain ⟨R,r⟩ := n
    exact ⟨{R},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr r),
      singleton_nonempty _,by simp⟩⟩
  obtain ⟨A,m,f⟩ := exists_max_image S Finset.card s
  obtain ⟨u,n',k⟩ := mem_filter.mp m
  have a := mem_powerset.mp u
  by_cases eq : A = C
  · subst A
    exact k.trans (Nat.add_le_add_right (card_le_card
      (show b.innerEdges C C ⊆ b.doubles C from fun _ t => (Board.inner_mem.mp t).1)) 1)
  obtain ⟨U,u,out,w⟩ := h.extend a n' eq
  have ins : insert U A ∈ S := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset u a),insert_nonempty _ _,
      by rw [card_insert_of_notMem out]; omega⟩
  have d := f _ ins
  rw [card_insert_of_notMem out] at d
  omega

end Sauer.Domains
