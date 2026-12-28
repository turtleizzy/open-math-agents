import Dec27CRMixedCRT

/-! The saturated pencil through the direction (0,1,1).
For every coprime slope, primitive representation of a unit is automatic
over every prime-power modulus away from 2, 3 and 7. -/
namespace ThreeCubesResearch.CRPencil

def F (u v k l : ℤ) := (u*k)^3+(v*k+l)^3+l^3

variable {p j : ℕ} {u v n k l X Y Z : ℤ}

def At (u v n : ℤ) (p j : ℕ) : Prop :=
  ∃ k l : ℤ, F u v k l ≡ n [ZMOD (p:ℤ)^j] ∧ ((p:ℤ)∣k → ¬(p:ℤ)∣l)

theorem respects : CRMixed.Respects (F u v) :=
  fun e g => (((e.mul_left _).pow 3).add (((e.mul_left _).add g).pow 3)).add (g.pow 3)

theorem plane (h : IsCoprime u v) :
    v*X=u*(Y-Z) ↔ ∃ k : ℤ, X=u*k ∧ Y=v*k+Z := by
  obtain ⟨a,b,g⟩ := h
  constructor
  · intro e
    refine ⟨a*X+b*(Y-Z),?_,?_⟩
    · linear_combination b*e-X*g
    linear_combination -a*e-(Y-Z)*g
  rintro ⟨k,rfl,rfl⟩
  ring

theorem primitive (h : IsCoprime u v) :
    Compress.Primitive (u*k) (v*k+l) l ↔ IsCoprime k l := by
  constructor
  · intro s
    apply CRSplit.coprime_of_prime
    exact fun p hp de dl => s p hp (dvd_mul_of_dvd_right de _)
      (dvd_add (dvd_mul_of_dvd_right de _) dl) dl
  intro s p hp e f g
  obtain ⟨a,b,eq⟩ := h
  have d : (p:ℤ)∣k := by
    rw [show k=a*(u*k)+b*((v*k+l)-l) by linear_combination -k*eq]
    exact dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right (dvd_sub f g) _)
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (s.isUnit_of_dvd' d g)

theorem hessian (h : IsCoprime u v) (hp : p.Prime) (gt : 5≤p) :
    let a := (u:ZMod p)^3+(v:ZMod p)^3
    let b := 3*(v:ZMod p)^2
    let c := 3*(v:ZMod p)
    b*c≠9*a*2 ∨ c^2≠3*b*2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := CRSplit.prime_two_three hp (by omega)
  dsimp only
  by_cases z : (v:ZMod p)=0
  · have hu : (u:ZMod p)≠0 := by
      intro e
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (h.isUnit_of_dvd'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp z))
    left
    simpa [z,show (9:ZMod p)=3*3 by ring] using
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h3) (pow_ne_zero 3 hu)) h2).symm
  right
  intro e
  apply mul_ne_zero (mul_ne_zero h3 h3) (pow_ne_zero 2 z)
  linear_combination -e

theorem field (h : IsCoprime u v) (hp : p.Prime) (gt : 5≤p)
    (h7 : p≠7) (hn : ¬(p:ℤ)∣n) :
    ∃ x y : ZMod p, ((u:ZMod p)*x)^3+((v:ZMod p)*x+y)^3+y^3=n := by
  by_cases big : 11≤p
  · let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,y,e⟩ := BinaryCubicValues.of_hessian big
      (Or.inr (hessian h hp gt)) (CRSplit.cast_ne hn)
    refine ⟨x,y,?_⟩
    unfold BinaryCubicValues.form at e
    linear_combination e
  have q : ∀ i : Fin 11, i.val.Prime → 5 ≤ i.val → i.val ≠ 7 → i.val=5 := by decide
  have eq : p=5 := q ⟨p,by omega⟩ hp gt h7
  subst p
  obtain ⟨y,e⟩ := (by decide : ∀ n : ZMod 5, ∃ y : ZMod 5, y^3+y^3=n) n
  exact ⟨0,y,by simpa using e⟩

theorem scale (hp : p.Prime) (h3 : ¬(p:ℤ)∣3) (hn : ¬(p:ℤ)∣n)
    (s : ∃ x y : ZMod p, ((u:ZMod p)*x)^3+((v:ZMod p)*x+y)^3+y^3=n)
    (j : ℕ) : At u v n p j := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := s
  have g : (F u v x.val y.val:ZMod p)*1^3=n := by
    unfold F
    push_cast
    simpa only [ZMod.natCast_zmod_val,one_pow,mul_one] using e
  obtain ⟨c,hc,_⟩ := Sixth.simple_cube hp h3 hn g (j+1)
  have q : F u v (c*x.val) (c*y.val) ≡ n [ZMOD (p:ℤ)^(j+1)] := by
    convert hc using 1
    unfold F
    ring
  refine ⟨_,_,q.of_dvd (pow_dvd_pow _ (by omega)),?_⟩
  intro dx dy
  have t : (p:ℤ)∣F u v (c*x.val) (c*y.val) := dvd_add (dvd_add
    (dvd_pow (dvd_mul_of_dvd_right dx _) (by decide))
    (dvd_pow (dvd_add (dvd_mul_of_dvd_right dx _) dy) (by decide)))
    (dvd_pow dy (by decide))
  exact hn (by simpa using dvd_add t (q.of_dvd (dvd_pow_self _ (by omega))).dvd)

theorem outside (h : IsCoprime u v) (hp : p.Prime) (hn : ¬(p:ℤ)∣42*n)
    (j : ℕ) : At u v n p j := by
  have ha : ¬(p:ℤ)∣42 := fun d => hn (dvd_mul_of_dvd_left d _)
  have hb : ¬(p:ℤ)∣n := fun d => hn (dvd_mul_of_dvd_right d _)
  have h3 : ¬(p:ℤ)∣3 := fun d => ha (dvd_trans d (by decide))
  have gt : 5≤p := by
    by_contra e
    exact ha (show (p:ℤ)∣42 from
      (by decide : ∀ i : Fin 5, i.val.Prime → (i.val:ℤ)∣42) ⟨p,by omega⟩ hp)
  have h7 : p≠7 := fun e => ha (by rw [e];decide)
  exact scale hp h3 hb (field h hp gt h7 hb) j

#print axioms plane
#print axioms primitive
#print axioms outside
end ThreeCubesResearch.CRPencil
