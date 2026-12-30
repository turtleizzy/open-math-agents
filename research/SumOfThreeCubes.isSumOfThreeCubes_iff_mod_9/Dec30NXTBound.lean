import Dec30NXTGapMain

/-! One large fixed Pell unit works through a whole level set of negative norm, with a linear upper bound. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {D N X Y U V M H : ℤ}

theorem pell_low (dp : 0<D) (nn : N<0) (e : X^2-D*Y^2=N) (hp : 0≤H)
    (hl : H+1 < |V|) : |X|+H < |D*V*Y| := by
  have k : |X| < |D*Y| := by
    have s : D*Y^2 ≤ (D*Y)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [show 1≤D by omega]) (sq_nonneg _)
    have q : |X|^2 < |D*Y|^2 := by rw [sq_abs,sq_abs];linarith only [e,nn,s]
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) q
  have b : 1≤ |D*Y| := by have := abs_nonneg X;omega
  rw [show D*V*Y=V*(D*Y) by ring,abs_mul]
  calc
    _ < |D*Y|+H*|D*Y| := add_lt_add_of_lt_of_le k (le_mul_of_one_le_right hp b)
    _ = (H+1)*|D*Y| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)

theorem pell_high (dp : 0<D) (e : X^2-D*Y^2=N) :
    |U*X+D*V*Y| ≤ (|U|+|D*V| *(1+|N|))*(|X|+1) := by
  have b : |Y|≤ |X|+|N| := by
    have n : |N|≤ |N|^2 := by
      rcases eq_or_ne N 0 with h|h
      · simp [h]
      nlinarith [show 1≤ |N| by have := abs_pos.mpr h;omega]
    have k : |Y|^2≤(|X|+|N|)^2 := by
      rw [sq_abs,add_sq,sq_abs]
      linarith only [n,e,neg_le_abs N,
        le_mul_of_one_le_left (sq_nonneg Y) (show 1≤D by omega),
        show 0≤2*|X| *|N| by positivity]
    exact le_of_sq_le_sq k (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (D*V)]
  have l : |X|+|N| ≤ (1+|N|)*(|X|+1) := by
    linarith only [show 0≤ |N| *|X| by positivity]
  rw [add_mul,mul_assoc |D*V|]
  exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (b.trans l) (abs_nonneg _))

theorem bounded_jump {u v : ℤ} (hu : u≠0) (hv : v≠0) (hd : D=discr u v)
    (dp : 0<D) (nn : N<0) (mp : M≠0) (hp : 0≤H) :
    ∃ K : ℤ, 0<K ∧ ∀ X Y : ℤ, X^2-D*Y^2=N →
      ∃ Z W : ℤ, Z^2-D*W^2=N ∧ M ∣ Z-X ∧ M ∣ W-Y ∧
        |X|+H < |Z| ∧ |Z|≤K*(|X|+1) := by
  obtain ⟨U,V,k,m1,m2,hh⟩ := unit hu hv hd dp mp (show 0≤H+1 by omega)
  have vn : V≠0 := by intro h;rw [h,abs_zero] at hh;omega
  refine ⟨|U|+|D*V| *(1+|N|),by positivity,?_⟩
  intro X Y e
  have big := pell_low dp nn e hp hh
  by_cases q : |X|+H < |U*X+D*V*Y|
  · obtain ⟨a,b,c⟩ := move D X Y U V k m1 m2
    exact ⟨_,_,a.trans e,b,c,q,pell_high dp e⟩
  obtain ⟨a,b,c⟩ := move D X Y U (-V) (by simpa using k) m1 (dvd_neg.mpr m2)
  refine ⟨_,_,a.trans e,b,c,?_,?_⟩
  · rw [show U*X+D*(-V)*Y=U*X-D*V*Y by ring]
    have f := abs_le.mp (le_of_not_gt q)
    by_contra! r
    have t := abs_le.mp r
    apply not_le_of_gt big
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa using (pell_high (U:=U) (V:= -V) dp e)

#print axioms bounded_jump

end Toric

end ThreeCubesResearch.NX
