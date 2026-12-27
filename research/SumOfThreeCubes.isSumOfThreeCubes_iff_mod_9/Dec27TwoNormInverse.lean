import Dec27TwoNormIntegral
import Dec27IDMenu

/-! Conversely, integral representations of noncubes admit infinitely many
two-norm certificates, with one fixed small denominator for the parameter. -/

namespace ThreeCubesResearch.TwoNorm
open NormGrid ID.Twist SumOfThreeCubes

variable {n x y z U B : ℤ} {k d p q r w : ℚ}

def equalNorm (n : ℤ) (d p q r w : ℚ) :=
  N d (first d p q)=N (n*d) (second d p q r w)

theorem lift_image (hn : n ≠ 0) (hk : k ≠ 1) (h : Image n x y z k 1) :
    ∃ p q r : ℚ, Integral n (1-k) p q r 1 (x+y) (y+z) ∧
      equalNorm n (1-k) p q r 1 := by
  obtain ⟨_,p,l,t,D,S,a,u,b,c,H,he,hx,hy,hz⟩ := h
  simp only [one_pow,mul_one,one_mul] at H he hx hy hz
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hd : 1-k ≠ 0 := sub_ne_zero.mpr hk.symm
  have hh : n*den n p (l-2*p) (t/n) 1 = D := by
    rw [H.den]
    unfold den
    field_simp
    ring
  have hu : ((x+y:ℤ):ℚ)=u := by push_cast; linarith only [hx,hy,H.sum he]
  have hb : ((y+z:ℤ):ℚ)=b := by push_cast; linarith only [hy,hz,H.sum he]
  refine ⟨p,l-2*p,t/n,⟨hn,by rw [sub_sub_cancel]; exact H.hk,H.hp,one_ne_zero,
    right_ne_zero_of_mul (hh.symm ▸ H.hd),?_,?_⟩,(unscale hn' hd).mpr he⟩
  · rw [hu,sub_sub_cancel]
    apply mul_left_cancel₀ hn'
    linear_combination u*hh + H.first
  · rw [hb]
    apply mul_left_cancel₀ hn'
    have hr : (n:ℚ)*l^3-t^3=3*p*b*D := by
      linear_combination -l*H.total - D*H.second + t*H.den
    have ht : (n:ℚ)*((n:ℚ)^2*(t/n)^3)=t^3 := by field_simp
    linear_combination 3*p*b*hh - hr + ht

theorem rescale (h : Integral n d p q r w U B) (he : equalNorm n d p q r w)
    {m : ℚ} (hm : m ≠ 0) :
    Integral n d (m*p) (m*q) (m*r) (m*w) U B ∧
      equalNorm n d (m*p) (m*q) (m*r) (m*w) := by
  have hD : den n (m*p) (m*q) (m*r) (m*w)=m^2*den n p q r w := by
    unfold den
    ring
  refine ⟨⟨h.hn,h.hd,mul_ne_zero hm h.hp,mul_ne_zero hm h.hw,?_,?_,?_⟩,?_⟩
  · rw [hD]
    exact mul_ne_zero (pow_ne_zero 2 hm) h.hD
  · rw [hD]
    linear_combination m^2*h.hu
  · rw [hD]
    linear_combination m^3*h.hb
  · unfold equalNorm first second N at he ⊢
    linear_combination m^3*he

theorem clear (p q r : ℚ) :
    ∃ a b c m : ℤ, m ≠ 0 ∧ (m:ℚ)*p=a ∧ (m:ℚ)*q=b ∧ (m:ℚ)*r=c := by
  refine ⟨p.num*q.den*r.den,p.den*q.num*r.den,p.den*q.den*r.num,
    p.den*q.den*r.den,?_,?_,?_,?_⟩
  · have hp := p.den_pos
    have hq := q.den_pos
    have hr := r.den_pos
    positivity
  all_goals
    push_cast
    simp only [← Rat.mul_den_eq_num]
    ring

def plane (n : ℤ) (k : ℚ) : Prop :=
  k ≠ 1 ∧ ∃ p q r w U B : ℤ,
    Integral n (1-k) p q r w U B ∧ equalNorm n (1-k) p q r w

theorem to_plane (hn : n ≠ 0) (hk : k ≠ 1) (h : Image n x y z k 1) : plane n k := by
  obtain ⟨p,q,r,hI,he⟩ := lift_image hn hk h
  obtain ⟨a,b,c,m,hm,ha,hb,hc⟩ := clear p q r
  have hp := rescale hI he (Int.cast_ne_zero.mpr hm)
  rw [ha,hb,hc,mul_one] at hp
  exact ⟨hk,a,b,c,m,_,_,hp⟩

theorem from_plane (h : plane n k) : IsSumOfThreeCubes n := by
  obtain ⟨hk,p,q,r,w,U,B,hI,he⟩ := h
  exact integral_norms hI (sub_ne_zero.mpr hk.symm) he

theorem infinite_planes (hnc : ∀ u : ℤ, u^3 ≠ n) :
    IsSumOfThreeCubes n ↔
      ∃ e : ℕ, 0 < e ∧ e ∣ n.natAbs ∧ e^3 ≤ n.natAbs ∧
        {k : ℚ | plane n k ∧ k.den ∣ e}.Infinite := by
  constructor
  · intro h
    obtain ⟨x,y,z,e,h0,h1,h2,hinf⟩ := (Inverse.bounded_lift hnc).mp h
    refine ⟨e,h0,h1,h2,hinf.mono ?_⟩
    rintro k ⟨hi,hk,he⟩
    exact ⟨to_plane (by simpa using Ne.symm (hnc 0)) hk hi,he⟩
  · rintro ⟨e,_,_,_,h⟩
    obtain ⟨k,hk,_⟩ := h.nonempty
    exact from_plane hk

#print axioms infinite_planes

end ThreeCubesResearch.TwoNorm
