import Dec26InertSymbol

/-! The product of cubic symbols over a list of inert primes. Repetition
allows either nonzero exponent modulo three. -/
namespace ThreeCubesResearch.InertSymbol
open EisensteinResidual CubicJacobi CubicFrobenius QuadraticAlgebra

def Product : List ℕ → Eis → Eis → Prop
  | [],_,T => T=1
  | q::l,C,T => ∃ A B : Eis, Symbol q C A ∧ Product l C B ∧ A*B=T

variable {l : List ℕ} {A B C T : Eis}

theorem combine (ha : Product l C A) (hb : Product l T B) :
    Product l (C*T) (A*B) := by
  induction l generalizing A B with
  | nil => simp [Product] at *;rw [ha,hb,one_mul]
  | cons q l ih =>
    obtain ⟨a,b,h1,h2,rfl⟩ := ha
    obtain ⟨c,d,h3,h4,rfl⟩ := hb
    exact ⟨a*c,b*d,mul h1 h3,ih h2 h4,by ring⟩

theorem star_product (ha : Product l C A) : Product l (star C) (star A) := by
  induction l generalizing A with
  | nil => simp [Product] at *;rw [ha,star_one]
  | cons q l ih =>
    obtain ⟨a,b,h1,h2,rfl⟩ := ha
    exact ⟨star a,star b,conj h1,ih h2,by rw [star_mul']⟩

theorem product_one (h : ∀ q∈l, Symbol q C 1) : Product l C 1 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.forall_mem_cons] at h
    exact ⟨1,1,h.1,ih h.2,one_mul _⟩

theorem product_trivial (ha : Product l C A) (h : ∀ q∈l,
    Inert q ∧ ¬(q:ℤ)∣C.norm ∧ (q:ℤ)∣(C*C).im) : A=1 := by
  induction l generalizing A with
  | nil => exact ha
  | cons q l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨a,b,h1,h2,rfl⟩ := ha
    rw [trivial h.1.1 h.1.2.1 h.1.2.2 h1,ih h2 h.2,one_mul]

theorem product_parity (ha : Product (2::l) C 1) (h : ∀ q∈l,
    Inert q ∧ ¬(q:ℤ)∣C.norm ∧ (q:ℤ)∣(C*C).im) : (2:ℤ)∣C.im := by
  obtain ⟨a,b,h1,h2,e⟩ := ha
  rw [product_trivial h2 h,mul_one] at e
  exact parity (e ▸ h1)

theorem valid {p : ℕ} [Fact p.Prime] (sp : p%3=1) (h : ∀ q∈l, Inert q) :
    (l.prod:ZMod p)≠0 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.forall_mem_cons] at h
    let : Fact q.Prime := ⟨h.1.1⟩
    rw [List.prod_cons,Nat.cast_mul]
    exact mul_ne_zero (separated (by have := h.1.2;omega)) (ih h.2)

theorem jacobi {p : ℕ} [Fact p.Prime] (sp : p%3=1) (h : ∀ q∈l, Inert q)
    {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3) :
    Product l (jacobiSum χ χ) (χ l.prod) := by
  induction l with
  | nil => simp [Product]
  | cons q l ih =>
    simp only [List.forall_mem_cons] at h
    let : Fact q.Prime := ⟨h.1.1⟩
    have ne : p≠q := by have := h.1.2;omega
    have hu := isUnit_iff_ne_zero.mpr (separated ne)
    have hc : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
    rw [List.prod_cons,Nat.cast_mul,map_mul]
    refine ⟨χ q,χ l.prod,⟨?_,?_⟩,ih h.2,rfl⟩
    · rw [←MulChar.pow_apply' _ (by decide : (3:ℕ)≠0),hc,MulChar.one_apply hu]
    · intro F _ _ f
      exact reciprocity ne h.1.2 f ho

theorem jacobi_of_cube {p : ℕ} [Fact p.Prime] (sp : p%3=1) (h : ∀ q∈l, Inert q)
    {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3)
    (hc : ∃ u : ZMod p, u^3=l.prod) :
    Product l (jacobiSum χ χ) 1 := by
  obtain ⟨u,hu⟩ := hc
  have hn : u≠0 := by
    intro he
    apply valid sp h
    rw [←hu,he,zero_pow (by decide : (3:ℕ)≠0)]
  have he : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  have hh := jacobi sp h ho
  rw [←hu,map_pow,←MulChar.pow_apply' _ (by decide : (3:ℕ)≠0),he,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hn)] at hh
  exact hh

end ThreeCubesResearch.InertSymbol
