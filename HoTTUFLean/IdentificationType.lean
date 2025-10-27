namespace HoTTUF

/-- Lean's equality type `Eq` has `Prop` as its target universe,
which makes it incompatible with the homotopy interpretation of type theory.

`Identification` is a type-valued inductive type of the same shape as `Eq`
that is used throughout this formalization to denote the type of identifications
between two terms of a given type. -/
inductive Identification {α : Type _} : α → α → Type _
  | refl (a : α) : Identification a a

/-- The type of identifications between two terms of a given type. -/
infix:50 " ≡ " => Identification

/-- The `𝒥` rule describing the elimination rule for the identification type. -/
def 𝒥 {α} : {u v : α} → (p : u ≡ v) →
    (𝒞 : {x : α} → u ≡ x → Type _) → (c : 𝒞 (.refl u)) → 𝒞 p
 | _, _, .refl u, 𝒞, c => c

/-- The unbiased elimination rule for identification types. -/
def 𝒥' {α} {u v : α} (p : u ≡ v) (𝒞 : {x y : α} → x ≡ y → Type _)
    (c : {x : α} → 𝒞 (.refl x)) : 𝒞 p :=
  𝒥 p (𝒞 := 𝒞 (x := u)) (c := c (x := u))

/-- The `𝓙` rule describing the elimination rule for the identification type.
    This version is derived from the `𝒥'` rule. -/
def 𝓙 {α} : {u v : α} → (p : u ≡ v) →
    (𝒞 : {x : α} → u ≡ x → Type _) → (c : 𝒞 (.refl u)) → 𝒞 p :=
  𝒥' (𝒞 := fun {a b} q ↦ (𝓒 : {x : α} → a ≡ x → Type _) → (𝓬 : 𝓒 (.refl a)) → 𝓒 q)
  (c := fun {a} 𝓒 𝓬 ↦ 𝓬)

/-- Transport in a type family along an identification. -/
def transport {α} (β : α → Type _) : {u v : α} → (p : u ≡ v) → β u → β v :=
  𝒥 (𝒞 := fun {u} _ ↦ β u)

/-- The action of a function on an identification. -/
def act {α β} (f : α → β) {u v : α} (p : u ≡ v) : f u ≡ f v :=
  𝒥 (𝒞 := fun {x} _ ↦ f u ≡ f x) p (.refl _)

/-- Flipping an identification. -/
abbrev flip {α} : {u v : α} → u ≡ v → v ≡ u :=
  𝒥' (𝒞 := fun {x y} _ ↦ y ≡ x) (c := .refl _)

/-- The "flip" of an identification. -/
postfix:max "⁻¹" => flip

/-- Flipping is involutive. -/
def flipInv {α} {u v : α} (p : u ≡ v) : p⁻¹⁻¹ ≡ p :=
  𝒥' p (𝒞 := fun {x y} q ↦ q⁻¹⁻¹ ≡ q) (c := .refl _)

/-- Pasting together of identifications. -/
def paste {α} {u v w : α} (p : u ≡ v) (q : v ≡ w) : u ≡ w :=
  transport (β := (u ≡ ·)) q p

infix:100 " ⋆ " => paste

/-- Pasting is associative. -/
def pasteAssoc {α} {u v w x : α} (p : u ≡ v) (q : v ≡ w) (r : w ≡ x) : (p ⋆ q) ⋆ r ≡ p ⋆ (q ⋆ r) :=
  𝒥 r (𝒞 := fun s ↦ (p ⋆ q) ⋆ s ≡ p ⋆ (q ⋆ s)) (c := .refl _)

/-- An identification composed with its flipping is trivial. -/
def pasteFlipTrivial {α} (x y : α) (p : x ≡ y) : p ⋆ p⁻¹ ≡ .refl x :=
  𝒥 p (𝒞 := fun q ↦ q ⋆ q⁻¹ ≡ .refl x) (c := .refl _)

/-- An identification pasted onto its flipping is trivial. -/
def pasteFlipTrivial' {α} (x y : α) (p : x ≡ y) : p⁻¹ ⋆ p ≡ .refl y :=
  𝒥 p (𝒞 := fun {z} q ↦ q⁻¹ ⋆ q ≡ .refl z) (c := .refl _)
