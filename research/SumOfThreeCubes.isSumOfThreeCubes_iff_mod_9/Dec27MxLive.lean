import Dec27MxDecode

/-! Simultaneous congruences through all powers of a composite modulus. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

def Live (n k m : ℤ) : Prop :=
  ∀ j : ℕ, ∃ x y z : ℤ, Near n k (m^j) x y z

variable {m A n k w y d D : ℤ}

theorem live (nd : d≠0) (hs : Supported m d)
    (h : UnitPart m d (w+y^2)) (hk : d∣k) (hb : d∣w*y+n+k)
    (ht : A^2*(d*m)∣T n k w y) (hr : Smooth (d*m) A n k w y) : Live n k m := by
  intro j
  obtain ⟨w',y',ew,ey,he⟩ := hr.lift ht (j+1+2)
  have hb' : d∣w'*y'+n+k :=
    ((((ew.mul ey).add_right n).add_right k).of_dvd (dvd_mul_right _ _)).dvd_iff.mpr hb
  obtain ⟨u,hu,eu⟩ := h.change (ew.add (ey.pow 2))
  have hd : d^2*m^(j+1)∣T n k w' y' := by
    apply dvd_trans _ he
    rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  have sd : Supported (m^(j+1)) d :=
    fun _ ce => hs (coprime_factor ce (dvd_pow_self _ (by omega)))
  obtain ⟨x,z,hz⟩ := decode nd ⟨u,hu.pow_left,eu⟩ sd hk hb' hd
  exact ⟨x,y',z,hz.reduce (pow_dvd_pow _ (by omega))⟩

theorem Live.unscale (o : Live (D^3*n) (D^3*k) m) (hd : IsCoprime m D) :
    Live n k m := by
  intro j
  obtain ⟨x,y,z,hn,hk⟩ := o j
  obtain ⟨t,ht⟩ := inverse_mod (hd.pow_left (m:=j))
  refine ⟨t*x,t*y,t*z,?_,?_⟩
  · rw [show (t*x)^3+(t*y)^3+(t*z)^3=t^3*(x^3+y^3+z^3) by ring]
    refine (hn.mul_left _).trans ?_
    rw [show t^3*(D^3*n)=(D*t)^3*n by ring]
    simpa only [one_pow,one_mul] using (ht.pow 3).mul_right n
  rw [show K (t*x) (t*y) (t*z)=t^3*K x y z by unfold K;ring]
  refine (hk.mul_left _).trans ?_
  rw [show t^3*(D^3*k)=(D*t)^3*k by ring]
  simpa only [one_pow,one_mul] using (ht.pow 3).mul_right k

theorem Live.factor (o : Live n k m) (h : d∣m) : Live n k d := by
  intro j
  obtain ⟨x,y,z,e⟩ := o j
  exact ⟨x,y,z,e.reduce (pow_dvd_pow_of_dvd h _)⟩

#print axioms live
#print axioms Live.unscale
end ThreeCubesResearch.GUCone.Approx.Fixed
