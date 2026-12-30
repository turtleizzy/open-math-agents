import Dec30LadderFrame

/-! Heights of primitive samples on the short frame. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Switch Block

structure Recorded (A W : Vec) (E p b X : ℕ) (d : Sample) : Prop where
  tag : Tag A W (X^(depth b)) d
  unit : ¬(p:ℤ)∣d.x
  primitive : IsCoprime d.x d.y
  low : (X:ℤ)^(depth b)≤2*height d*(X:ℤ)^(side b)
  high : height d≤ width (order b) p*(X:ℤ)^(side b)
  gp : 0< d.g
  gb : d.g≤ E*(X:ℤ)^(cap b)
  kb : |d.k|≤(X:ℤ)^(cap b+2*m b)

variable {p b t E X B : ℕ} {A W : Vec} {R : ℤ} {d : Sample}

theorem width_pos (t p : ℕ) : 1≤ width t p :=
  le_add_of_nonneg_right (by positivity)

theorem lean_width {x y : ℤ} (a : |x|≤ R) (v : |y|≤ R) (i : Slots t) (p : ℕ) :
    |x+(p:ℤ)*i.val*y|≤ width t p*R := by
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),width,add_mul,one_mul]
  have l : (i.val:ℤ)≤2*(t:ℤ) := by exact_mod_cast (show i.val≤2*t by omega)
  gcongr

theorem Frame.upper (F : Frame A W p B R) (i : Slots t)
    (a : d.x=F.X i) (c : d.y=F.Y i) :
    height d≤ width t p*R := by
  obtain ⟨s,k,v,w⟩ := F.bounds
  rw [height,a,c]
  exact max_le (lean_width s v i p) (lean_width k w i p)

theorem Frame.lower (F : Frame A W p B R) (i : ℕ)
    (a : d.x=F.X i) (c : d.y=F.Y i) :
    (B:ℤ)≤2*height d*R := by
  obtain ⟨_,_,l,r⟩ := F.bounds
  have h : d.x*F.v-d.y*F.u=(B:ℤ) := by rw [a,c,F.area]
  have w := abs_sub (d.x*F.v) (d.y*F.u)
  rw [h,abs_of_nonneg (Int.natCast_nonneg _),abs_mul,abs_mul] at w
  apply w.trans
  rw [show 2*height d*R=height d*R+height d*R by ring]
  exact add_le_add (mul_le_mul (le_max_left _ _) r (abs_nonneg _) (height_nn d))
    (mul_le_mul (le_max_right _ _) l (abs_nonneg _) (height_nn d))

theorem Recorded.unitAt {e q : ℕ} (h : Recorded A W E p b X d) (hp : p.Prime)
    (eq : q=p^e) : IsCoprime (q:ℤ) d.x := by
  have k : IsCoprime (p:ℤ) d.x := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    exact fun w => h.unit (Int.natCast_dvd.mpr w)
  rw [eq,Nat.cast_pow]
  exact k.pow_left

#print axioms Frame.lower
#print axioms Recorded.unitAt

end ThreeCubesResearch.Ladder
