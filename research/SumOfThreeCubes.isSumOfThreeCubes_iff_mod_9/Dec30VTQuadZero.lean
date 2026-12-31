import Dec30VTForbidden

/-! A density-zero theorem for all integer moves from seeds with a shared quadratic factor. -/
namespace ThreeCubesResearch.VT.Ban

open CubeDetect Filter Topology Bridge.Reflect

set_option maxHeartbeats 2200000

variable {p : ℕ} {a b c n x y z d m k : ℤ}

theorem Pair.down (h : Pair k a b c) (i : d∣k) : Pair d a b c := by
  rcases h with v|v|v
  · exact .inl ⟨i.trans v.1,i.trans v.2⟩
  · exact .inr (.inl ⟨i.trans v.1,i.trans v.2⟩)
  exact .inr (.inr ⟨i.trans v.1,i.trans v.2⟩)

theorem rise (h : n-m∣m*k) (i : Pair k a b c)
    (t : Path a b c (x^3) (y^3) (z^3)) (e : x^3+y^3+z^3=n) : Rise m n := by
  have l {a b : ℤ} (v : k∣a ∨ k∣b) : n-m∣m*a*b := by
    rw [mul_assoc]
    exact h.trans (mul_dvd_mul (dvd_refl m)
      (v.elim (fun j => dvd_mul_of_dvd_left j _) (fun j => dvd_mul_of_dvd_right j _)))
  unfold Pair at i
  exact ⟨a,b,c,x,y,z,l (by tauto),l (by tauto),l (by tauto),t,e⟩

def Quad (d n : ℤ) :=
  ∃ t a b c x y z : ℤ, 3*t=d^3*n ∧ Pair (t^2-t+1) a b c ∧
    Path a b c (x^3) (y^3) (z^3) ∧ x^3+y^3+z^3=n

theorem quad (u : d∣9) : Avoid 3 (fun n : ℕ => Quad d n) := by
  intro p i
  let : Fact p.Prime := ⟨i.1⟩
  obtain ⟨r,h,j⟩ := forbidden i
  have k : (3:ZMod p)≠0 := by
    intro l
    exact i.2.2 0 (by push_cast;rw [l];norm_num)
  have l : (d:ZMod p)≠0 := by
    intro z
    have q : (p:ℤ)∣9 := ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z).trans u
    have b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr q
    apply pow_ne_zero 2 k
    rw [show (3:ZMod p)^2=((9:ℤ):ZMod p) by norm_num,b]
  refine ⟨3*r/d^3,?_⟩
  rintro n ⟨t,a,b,c,x,y,z,e,g,w,s⟩ q
  have m : (d:ZMod p)^3*n=3*r := by rw [q,mul_div_cancel₀ _ (pow_ne_zero 3 l)]
  have v : (t:ZMod p)=r := by
    apply mul_left_cancel₀ k
    rw [←m]
    simpa using congrArg (Int.cast (R:=ZMod p)) e
  have f : (p:ℤ)∣t^2-t+1 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [v,h]
  obtain ⟨y,nj⟩ := local_cube (g.down f) i.1 w s
  apply j (d*y)
  rw [mul_pow,nj,Int.cast_natCast,m]

theorem quad_zero (u : d∣9) :
    Tendsto (freq (fun n : ℕ => Quad d n)) atTop (𝓝 0) := (quad u).zero three

#print axioms rise
#print axioms quad_zero

end ThreeCubesResearch.VT.Ban
