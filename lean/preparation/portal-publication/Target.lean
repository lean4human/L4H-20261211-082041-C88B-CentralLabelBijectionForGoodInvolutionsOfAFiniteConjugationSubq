import Mathlib

-- Source §2: for a subset `X` of a group, `H = ⟨X⟩`.
-- `Z(H)` as a subset of the ambient group: elements of `H` commuting with all of `H`.
def centerOfGenerated {G : Type} [Group G] (X : Set G) : Set G :=
  {z | z ∈ Subgroup.closure X ∧ ∀ h ∈ Subgroup.closure X, z * h = h * z}

-- Source eq. (1), restricted to the conjugation quandle `Conj X` (`s_x(y) = x y x⁻¹`):
-- `ρ : X → X` with `ρ² = id`, `ρ s_x = s_x ρ` and `s_{ρ(x)} = s_x⁻¹` (as maps on `X`).
def IsGoodInvolutionOn {G : Type} [Group G] (X : Set G) (ρ : X → X) : Prop :=
  (∀ x : X, ρ (ρ x) = x) ∧
  (∀ x y w : X, (w : G) = x * y * (x : G)⁻¹ → ((ρ w : X) : G) = x * (ρ y : G) * (x : G)⁻¹) ∧
  (∀ x y : X, (ρ x : G) * y * (ρ x : G)⁻¹ = (x : G)⁻¹ * y * x)

-- Source Lemma 2 (`lem:labels`): central labels `z : X → Z(H)`, invariant on each
-- `H`-conjugacy class, with `z(x)x⁻¹ ∈ X` and `z(z(x)x⁻¹) = z(x)`.
def IsCentralLabel {G : Type} [Group G] (X : Set G) (z : X → G) : Prop :=
  (∀ x : X, z x ∈ centerOfGenerated X) ∧
  (∀ x y : X, (∃ h ∈ Subgroup.closure X, (y : G) = h * x * h⁻¹) → z x = z y) ∧
  (∀ x : X, z x * (x : G)⁻¹ ∈ X) ∧
  (∀ x w : X, (w : G) = z x * (x : G)⁻¹ → z w = z x)

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (X : Set G),
    X.Nonempty →
    (∀ x ∈ X, ∀ y ∈ X, x * y * x⁻¹ ∈ X) →
    ∃ e : {ρ : X → X // IsGoodInvolutionOn X ρ} ≃ {z : X → G // IsCentralLabel X z},
      ∀ (ρ : {ρ : X → X // IsGoodInvolutionOn X ρ}) (x : X),
        ((ρ.1 x : X) : G) = (e ρ).1 x * (x : G)⁻¹
