import Dec27UnscaledDivide

/-! Primitive binary divisors in the cubic order may be assigned simultaneously. -/
namespace ThreeCubesResearch.Unscaled
open NormGrid GUCone.Approx ThreeFactors

def lin (a b : ℤ) : Vec ℤ := ⟨a,b,0⟩

theorem nlin (n a b : ℤ) : N n (lin a b)=bin n a b := by simp [N,lin,bin]

variable {n a b c d r z : ℤ} {A D : Vec ℤ}

structure Root (n z : ℤ) (A : Vec ℤ) : Prop where
  cube : z^3 ≡ n [ZMOD N n A]
  eval : N n A ∣ ev z A

theorem root_lin (h : IsCoprime (bin n a b) b) : ∃ z, Root n z (lin a b) := by
  obtain ⟨i,hi⟩ := inverse_mod h
  let z := i*(-a)
  have e : b*z ≡ -a [ZMOD bin n a b] := by
    unfold z
    rw [←mul_assoc]
    simpa using hi.mul_right (-a)
  refine ⟨z,?_,?_⟩
  · rw [nlin]
    apply cancel (show IsCoprime (bin n a b) (b^3) from h.pow_right)
    rw [←mul_pow]
    exact (e.pow 3).trans <| Int.modEq_iff_dvd.mpr ⟨1,by unfold bin;ring⟩
  rw [nlin]
  simpa [ev,lin] using Int.modEq_zero_iff_dvd.mp
    (show a+b*z ≡ 0 [ZMOD bin n a b] by simpa using e.add_left a)

theorem Root.mulRoot (h : Root n a A) (g : Root n b D)
    (cp : IsCoprime (N n A) (N n D)) :
    ∃ z, Root n z (mul n A D) := by
  obtain ⟨z,ha,hb⟩ := crt cp a b
  have he : z^3 ≡ n [ZMOD N n A*N n D] :=
    Int.modEq_iff_dvd.mpr (cp.mul_dvd ((ha.pow 3).trans h.cube).dvd
      ((hb.pow 3).trans g.cube).dvd)
  have ea : N n A∣ev z A :=
    ((Int.ModEq.refl A.r |>.add (ha.mul_left A.s)).add ((ha.pow 2).mul_left A.t)).dvd_iff.mpr h.eval
  have eb : N n D∣ev z D :=
    ((Int.ModEq.refl D.r |>.add (hb.mul_left D.s)).add ((hb.pow 2).mul_left D.t)).dvd_iff.mpr g.eval
  refine ⟨z,by rw [NormGrid.norm_mul];exact he,?_⟩
  rw [NormGrid.norm_mul,eval_mul]
  exact dvd_add (mul_dvd_mul ea eb) (dvd_mul_of_dvd_left he.dvd _)

theorem Root.divide (h : Root n z A) {V R : Vec ℤ}
    (nz : N n A≠0) (cp : IsCoprime (N n A) r)
    (e : mul n D V=sc r R) (hd : N n A ∣ ev z D) :
    ∃ C, mul n A C=R := by
  have ht : N n A ∣ ev z (mul n D V) := by
    rw [eval_mul]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left h.cube.dvd _)
  rw [e, show ev z (sc r R)=r*ev z R by simp [ev,sc];ring] at ht
  exact div_eval nz h.cube.dvd h.eval (cp.dvd_of_dvd_mul_left ht)

theorem Root.place {q l G : ℤ} (j : Root n z A) (s : Scale n d q c)
    (cp : IsCoprime (N n A) (n*h n q c l))
    (co : IsCoprime (N n A) G) (v : ℤ) :
    ∃ u : ℤ, ∀ t : ℤ, t ≡ u [ZMOD G*N n A] →
      t ≡ v [ZMOD G] ∧ N n A ∣ ev z (left n q c l t) := by
  obtain ⟨i,hi⟩ := inverse_mod cp.of_mul_right_right
  obtain ⟨a,av,ai⟩ := crt co.symm v (i*ev z (Unscaled.u n q l))
  refine ⟨a,fun t ht => ⟨(ht.of_dvd (dvd_mul_right _ _)).trans av,
    s.root l j.cube ?_ cp.of_mul_right_left⟩⟩
  refine (((ht.of_dvd (dvd_mul_left _ _)).trans ai).mul_left _).trans ?_
  rw [←mul_assoc]
  simpa only [one_mul] using hi.mul_right (ev z (Unscaled.u n q l))

#print axioms root_lin
#print axioms Root.place
end ThreeCubesResearch.Unscaled
