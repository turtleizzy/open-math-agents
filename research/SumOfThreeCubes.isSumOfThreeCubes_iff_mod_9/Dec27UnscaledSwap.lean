import Dec27UnscaledRoot

/-! Exchanging primitive divisors with the two side factors simultaneously. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid ThreeFactors

variable {n q c l v t m z : ℤ} {A D R V W T U C : Vec ℤ}

theorem shuffle (n : ℤ) (A D V W : Vec ℤ) :
    mul n (mul n A D) (mul n V W) = mul n (mul n A V) (mul n D W) := by
  rw [Factors.assoc,←Factors.assoc n D,NormGrid.mul_comm n D V,
    Factors.assoc n V,←Factors.assoc]

theorem exchange (hm : m≠0) (el : mul n A (mul n V W) = sc m (mul n (mul n D R) C))
    (e : mul n A (mul n (mul n T V) (mul n U W)) = sc m (base z 1)) :
    triple n (mul n D T) (mul n R U) C = base z 1 := by
  rw [shuffle n T V U W,NormGrid.mul_comm n (mul n T U),←Factors.assoc,
    el,mul_sc] at e
  rw [←sc_inj hm e]
  unfold triple
  rw [shuffle n D T R U, Factors.assoc,NormGrid.mul_comm n (mul n T U) C,
    ←Factors.assoc]

theorem near_left (ht : t ≡ v [ZMOD m]) :
    congruent m (left n q c l t) (left n q c l v) :=
  ⟨((((ht.pow 2).mul_left _).sub (Int.ModEq.refl _)).mul_left _),
    Int.ModEq.refl _, Int.ModEq.refl _⟩

theorem near_side (ht : t ≡ v [ZMOD m]) :
    congruent m (side n q c l t) (side n q c l v) :=
  ⟨((ht.pow 2).mul_left _).add (ht.mul_left _),ht.mul_left _,(ht.mul_left _).add_left _⟩

theorem side_div (ht : t ≡ v [ZMOD B n q c l v*m]) (D : Vec ℤ) :
    ∃ F Q, mul n Q (side n q c l v)=side n q c l t ∧ F=mul n D Q ∧
      N n F ≡ N n D [ZMOD m] ∧
      B n q c l v*N n F=N n D*B n q c l t := by
  obtain ⟨Q,hQ,e⟩ := quotient (near_side (n:=n) (q:=q) (c:=c) (l:=l) ht)
  refine ⟨_,Q,hQ,rfl,?_,?_⟩
  · rw [NormGrid.norm_mul]
    simpa using e.mul_left (N n D)
  unfold B
  rw [←hQ,NormGrid.norm_mul,NormGrid.norm_mul]
  ring

#print axioms exchange
end ThreeCubesResearch.Unscaled
