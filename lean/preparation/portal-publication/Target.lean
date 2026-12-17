import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

universe u

/-- Internal cuts are indexed by the zero-based position they follow. -/
abbrev Mitrovic53Cuts (n : ℕ) := Finset (Fin (n - 1))

def Mitrovic53SameBlock {n : ℕ} (cuts : Mitrovic53Cuts n) (i j : Fin n) : Prop :=
  ∀ c ∈ cuts, (i.val ≤ c.val ↔ j.val ≤ c.val)

abbrev Mitrovic53BlockPosition {n : ℕ} (cuts : Mitrovic53Cuts n) (a : Fin n) :=
  {i : Fin n // Mitrovic53SameBlock cuts a i}

abbrev Mitrovic53InducedBlock {n : ℕ} {α : Type u} (listing : Fin n ≃ α)
    (cuts : Mitrovic53Cuts n) (a : Fin n) :=
  {x : α // Mitrovic53SameBlock cuts a (listing.symm x)}

def Mitrovic53BlockListing {n : ℕ} {α : Type u} (listing : Fin n ≃ α)
    (cuts : Mitrovic53Cuts n) (a : Fin n) :
    Mitrovic53BlockPosition cuts a ≃ Mitrovic53InducedBlock listing cuts a where
  toFun i := ⟨listing i.val, by simpa only [Equiv.symm_apply_apply] using i.property⟩
  invFun x := ⟨listing.symm x.val, x.property⟩
  left_inv i := Subtype.ext (listing.symm_apply_apply i.val)
  right_inv x := Subtype.ext (listing.apply_symm_apply x.val)

/-- Each consecutive block lists its induced order as a linear extension. -/
def Mitrovic53Compatible {n : ℕ} {α : Type u} (r : α → α → Prop)
    (listing : Fin n ≃ α) (cuts : Mitrovic53Cuts n) : Prop :=
  ∀ (a : Fin n) (i j : Mitrovic53BlockPosition cuts a), i.val < j.val →
    ¬ r (Mitrovic53BlockListing listing cuts a j).val
        (Mitrovic53BlockListing listing cuts a i).val

noncomputable def Mitrovic53CompatibleCuts {n : ℕ} (r : Fin n → Fin n → Prop)
    (listing : Equiv.Perm (Fin n)) : Finset (Mitrovic53Cuts n) :=
  @Finset.filter _ (Mitrovic53Compatible r listing) (Classical.decPred _) Finset.univ

noncomputable def Mitrovic53Automorphisms {n : ℕ} (r : Fin n → Fin n → Prop) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun f => ∀ x y, r (f x) (f y) ↔ r x y) (Classical.decPred _) Finset.univ

noncomputable def Mitrovic53Fiber {n : ℕ} (r : Fin n → Fin n → Prop)
    (listing : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (fun other => Mitrovic53CompatibleCuts r other = Mitrovic53CompatibleCuts r listing)
    (Classical.decPred _) Finset.univ

noncomputable def Mitrovic53FiberSizes {n : ℕ} (r : Fin n → Fin n → Prop) : Finset ℕ := by
  classical
  exact Finset.univ.image fun listing => (Mitrovic53Fiber r listing).card

theorem Mitrovic53FiberSizesNonempty {n : ℕ} (r : Fin n → Fin n → Prop) :
    (Mitrovic53FiberSizes r).Nonempty :=
  ⟨(Mitrovic53Fiber r (Equiv.refl _)).card,
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩

/-- Mitrović, Linear function of a poset, Conjecture 5.3. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [IsPartialOrder (Fin n) r],
    (Mitrovic53Automorphisms r).card =
      (Mitrovic53FiberSizes r).min' (Mitrovic53FiberSizesNonempty r)
