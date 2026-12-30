import Dec30QCPackProduct

/-! A compositional certificate for ordinary ring expressions in two variables.
Only the degree, mass and packed integer need kernel evaluation. -/
namespace ThreeCubesResearch.QC

namespace Pack

universe u

structure Code (B D : ℕ) where
  degree : ℕ
  size : ℕ
  packed : ℤ
  value : {R : Type u} → [CommRing R] → R → R → R
  valid : ∃ l, bound l degree ∧ mass l = size ∧
    eval l (B : ℤ) ((B : ℤ)^D) = packed ∧
    ∀ {R : Type u} [CommRing R] (m x : R), eval l m x = value m x

namespace Code
variable {B D : ℕ}

def term (p q : ℕ) (c : ℤ) : Code B D where
  degree := p
  size := c.natAbs
  packed := c * (B : ℤ)^p * ((B : ℤ)^D)^q
  value := fun {_} [_] m x => c * m^p * x^q
  valid := by
    refine ⟨[⟨p,q,c⟩], ?_, ?_, ?_, ?_⟩ <;> simp [bound, mass, eval]

def update (a : Code.{u} B D)
    (f : {R : Type u} → [CommRing R] → R → R → R)
    (h : ∀ {R : Type u} [CommRing R] (m x : R), a.value m x = f m x) : Code B D where
  degree := a.degree
  size := a.size
  packed := a.packed
  value := f
  valid := by
    obtain ⟨l, hl, hm, he, hv⟩ := a.valid
    exact ⟨l, hl, hm, he, fun m x => (hv m x).trans (h m x)⟩

def first (B D : ℕ) : Code B D :=
  update (term 1 0 1) (fun {_} [_] m _ => m) (by intros; simp [term])
def second (B D : ℕ) : Code B D :=
  update (term 0 1 1) (fun {_} [_] _ x => x) (by intros; simp [term])

instance (n : ℕ) : OfNat (Code B D) n :=
  ⟨update (term 0 0 n) (fun {_} [_] _ _ => n) (by intros; simp [term])⟩

def add (a b : Code B D) : Code B D where
  degree := max a.degree b.degree
  size := a.size + b.size
  packed := a.packed + b.packed
  value := fun {_} [_] m x => a.value m x + b.value m x
  valid := by
    obtain ⟨l, hl, hml, hel, hvl⟩ := a.valid
    obtain ⟨k, hk, hmk, hek, hvk⟩ := b.valid
    refine ⟨l++k, bound_add hl hk, ?_, ?_, ?_⟩
    · rw [mass_add, hml, hmk]
    · rw [eval_add, hel, hek]
    · intro R _ m x
      rw [eval_add, hvl, hvk]

instance : Add (Code B D) := ⟨add⟩

def mul (a b : Code B D) : Code B D where
  degree := a.degree + b.degree
  size := a.size * b.size
  packed := a.packed * b.packed
  value := fun {_} [_] m x => a.value m x * b.value m x
  valid := by
    obtain ⟨l, hl, hml, hel, hvl⟩ := a.valid
    obtain ⟨k, hk, hmk, hek, hvk⟩ := b.valid
    refine ⟨prod l k, bound_prod hl hk, ?_, ?_, ?_⟩
    · rw [mass_prod, hml, hmk]
    · rw [eval_prod, hel, hek]
    · intro R _ m x
      rw [eval_prod, hvl, hvk]

instance : Mul (Code B D) := ⟨mul⟩

instance : Neg (Code B D) :=
  ⟨fun a => update (mul (term 0 0 (-1)) a)
    (fun {_} [_] m x => -a.value m x) (by intros; simp [mul, term])⟩

instance : Sub (Code B D) :=
  ⟨fun a b => update (add a (-b))
    (fun {_} [_] m x => a.value m x - b.value m x) (by
      intro R _ m x
      exact (sub_eq_add_neg _ _).symm)⟩

def pow (a : Code B D) (n : ℕ) : Code B D where
  degree := a.degree * n
  size := a.size ^ n
  packed := a.packed ^ n
  value := fun {_} [_] m x => a.value m x ^ n
  valid := by
    obtain ⟨l, hl, hm, he, hv⟩ := a.valid
    refine ⟨exp l n, bound_exp hl n, ?_, ?_, ?_⟩
    · rw [mass_exp, hm]
    · rw [eval_exp, he]
    · intro R _ m x
      rw [eval_exp, hv]

instance : Pow (Code B D) ℕ := ⟨pow⟩

theorem checked (a : Code.{u} B D)
    (hd : a.degree < D) (hs : a.size < B) (hp : a.packed = 0)
    {R : Type u} [CommRing R] (m x : R) : a.value m x = 0 := by
  obtain ⟨l, hl, hm, he, hv⟩ := a.valid
  rw [← hv]
  exact from_packed hl hd (hm ▸ hs) (he.trans hp) m x

#print axioms checked

end Code

end Pack

end ThreeCubesResearch.QC
