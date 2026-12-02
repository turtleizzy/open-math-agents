import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic conjugate secants on the sum-of-three-cubes surface

For D = −(q³+2)/6 the direction (1+√D, 1−√D, q) has cube sum zero.
Put α=1+√D and β=1−√D. The point (αT+β², βT−α², qT)
has cube sum s for the unique T satisfying

  3αβq³T = β⁶−α⁶−s.

Clearing the common denominator H gives the coefficient triples A and B below.
The identity `secant_factorization` can also be used directly as their definition
by parametrization and proves both conjugates lie on the surface. The remaining
root t yields the rational third intersection. Multiplying its coordinates by u
gives a point on the surface of target n=u³s.

The last theorem rules out integer outputs from this parametrization for targets
of 2-adic valuation 1 or 2, including 114. All three parameters q,s,u are rational.
-/

namespace ThreeCubesResearch.QuadraticTraceDescent

private abbrev val (x : ℚ) := padicValRat 2 x
private def Exact (x : ℚ) (j : ℤ) := x≠0 ∧ val x=j
private def AtLeast (x : ℚ) (j : ℤ) := x=0 ∨ j≤val x

private theorem exact_self {x : ℚ} (hx : x≠0) : Exact x (val x) := ⟨hx,rfl⟩
private theorem Exact.mul {x y : ℚ} {j k : ℤ} (hx : Exact x j) (hy : Exact y k) :
    Exact (x*y) (j+k) := ⟨mul_ne_zero hx.1 hy.1,(padicValRat.mul hx.1 hy.1).trans (by change val x+val y=_; rw [hx.2,hy.2])⟩
private theorem Exact.pow {x : ℚ} {j : ℤ} (hx : Exact x j) (i : ℕ) :
    Exact (x^i) (i*j) := ⟨pow_ne_zero _ hx.1,(padicValRat.pow _).trans (by change _*val x=_; rw [hx.2])⟩
private theorem Exact.neg {x : ℚ} {j : ℤ} (hx : Exact x j) : Exact (-x) j :=
  ⟨neg_ne_zero.mpr hx.1,(padicValRat.neg _).trans hx.2⟩
private theorem Exact.lower {x : ℚ} {j k : ℤ} (hx : Exact x j) (h : k≤j) : AtLeast x k :=
  Or.inr (hx.2 ▸ h)
private theorem AtLeast.add {x y : ℚ} {j : ℤ} (hx : AtLeast x j) (hy : AtLeast y j) :
    AtLeast (x+y) j := by
  rcases hx with rfl|hx
  · simpa using hy
  rcases hy with rfl|hy
  · simp [AtLeast]; exact Or.inr hx
  by_cases e : x+y=0
  · exact Or.inl e
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add e))
private theorem Exact.add_of_lower {x y : ℚ} {j k : ℤ} (hx : Exact x j) (hy : AtLeast y k) (h : j<k) :
    Exact (x+y) j := by
  rcases hy with rfl|hy
  · simpa using hx
  by_cases hy0 : y=0
  · simpa [hy0] using hx
  have hv : val x < val y := by rw [hx.2]; omega
  have hs : x+y≠0 := by
    intro e
    have he := eq_neg_of_add_eq_zero_left e
    have ve : val x=val y := he ▸ padicValRat.neg _
    omega
  exact ⟨hs,(padicValRat.add_eq_of_lt hs hx.1 hy0 hv).trans hx.2⟩
private theorem Exact.add_min {x y : ℚ} {j k : ℤ} (hx : Exact x j) (hy : Exact y k) (h : j≠k) :
    Exact (x+y) (min j k) := by
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [min_eq_left hl.le]; exact hx.add_of_lower (hy.lower le_rfl) hl
  · rw [min_eq_right hl.le,add_comm]; exact hy.add_of_lower (hx.lower le_rfl) hl

private theorem int_exact (a : ℤ) (j : ℕ) (hn : a≠0) (hd : (2:ℤ)^j∣a)
    (hnd : ¬(2:ℤ)^(j+1)∣a) : Exact (a:ℚ) j := by
  have lo := ((padicValInt_dvd_iff (p:=2) j a).1 hd).resolve_left hn
  have hi : ¬j+1≤padicValInt 2 a := fun h => hnd ((padicValInt_dvd_iff _ _).2 (Or.inr h))
  refine ⟨by exact_mod_cast hn,?_⟩
  change padicValRat 2 (a:ℚ) = (j:ℤ)
  rw [padicValRat.of_int]
  omega

private theorem v2 : Exact 2 1 := int_exact 2 1 (by decide) (by decide) (by decide)
private theorem v8 : Exact 8 3 := int_exact 8 3 (by decide) (by decide) (by decide)
private theorem v40 : Exact 40 3 := int_exact 40 3 (by decide) (by decide) (by decide)
private theorem v32 : Exact (-32) 5 := int_exact (-32) 5 (by decide) (by decide) (by decide)
private theorem v216 : Exact 216 3 := int_exact 216 3 (by decide) (by decide) (by decide)
private theorem v108 : Exact 108 2 := int_exact 108 2 (by decide) (by decide) (by decide)
private theorem v12 : Exact 12 2 := int_exact 12 2 (by decide) (by decide) (by decide)
private theorem v27 : Exact (-27) 0 := int_exact (-27) 0 (by decide) (by decide) (by decide)

def normDen (q s : ℚ) := 216*s^2*(q^3+2)+q^6*(q^6+40*q^3-32)^2

private theorem shapes {q : ℚ} {t : ℤ} (hq : Exact q t) :
    Exact (q^3+2) (min (3*t) 1) ∧ Exact (q^6+40*q^3-32) (if t≤0 then 6*t else 5) := by
  refine ⟨(hq.pow 3).add_min v2 (by norm_num; omega),?_⟩
  have a := hq.pow 6
  have b := v40.mul (hq.pow 3)
  by_cases ht : t≤0
  · rw [if_pos ht,sub_eq_add_neg,add_assoc]
    apply a.add_of_lower ((b.lower (k:=6*t+1) (by norm_num; omega)).add (v32.lower (by omega)))
    omega
  · rw [if_neg ht,sub_eq_add_neg,add_comm]
    exact v32.add_of_lower ((a.lower (k:=6) (by norm_num; omega)).add (b.lower (by norm_num; omega))) (by decide)

private theorem norm_val {q s : ℚ} {t e w k : ℤ} (hq : Exact q t) (hs : Exact s e)
    (hw : w=1 ∨ w=2) (he : w=3*k+e) :
    Exact (normDen q s) (min (3+2*e+min (3*t) 1) (6*t+2*(if t≤0 then 6*t else 5))) := by
  obtain ⟨hplus,hg⟩ := shapes hq
  apply ((v216.mul (hs.pow 2)).mul hplus).add_min ((hq.pow 6).mul (hg.pow 2))
  split_ifs <;> simp only [Nat.cast_ofNat] <;> omega

private theorem chart_sum_order {n x y : ℤ} {q s u : ℚ} {w : ℤ}
    (qn : q≠0) (q8 : q^3+8≠0) (un : u≠0) (sn : s≠0) (hw : w=1 ∨ w=2)
    (hn : Exact (n:ℚ) w) (num : u^3*s=(n:ℚ))
    (su : ((x+y:ℤ):ℚ)*normDen q s=108*u*s*q^6*(q^3+8)^2) :
    w < val (x+y:ℤ) ∨ (w=2 ∧ val q=0 ∧ val s= -1 ∧ val u=1 ∧ val (x+y:ℤ)=2) := by
  let t := val q
  let e := val s
  let k := val u
  have hq := exact_self qn
  have hs := exact_self sn
  have hu := exact_self un
  have he : w=3*k+e := by
    have H := ((hu.pow 3).mul hs).2
    rw [num,hn.2] at H
    exact H
  have d := norm_val hq hs hw he
  have E := (((v108.mul hu).mul hs).mul (hq.pow 6)).mul ((exact_self q8).pow 2)
  have xy : ((x+y:ℤ):ℚ)≠0 := by intro h; exact E.1 (by rw [← su,h,zero_mul])
  have ord := ((exact_self xy).mul d).2
  rw [su,E.2] at ord
  have j := padicValRat.min_le_padicValRat_add (p:=2) q8
  change min (val (q^3)) (val 8)≤ val (q^3+8) at j
  rw [(hq.pow 3).2,v8.2] at j
  have j' : t≤0 → val (q^3+8)=3*t := by
    intro ht
    exact ((hq.pow 3).add_of_lower (v8.lower le_rfl) (by change 3*t<3; omega)).2
  change w < val (x+y:ℤ) ∨ (w=2 ∧ t=0 ∧ e= -1 ∧ k=1 ∧ val (x+y:ℤ)=2)
  change 2+k+e+6*t+2*val (q^3+8)= val (x+y:ℤ)+min (3+2*e+min (3*t) 1)
    (6*t+2*(if t≤0 then 6*t else 5)) at ord
  change min (3*t) 3≤val (q^3+8) at j
  split_ifs at ord <;> omega

def zFactor (q s : ℚ) := (-27)*s^2 + (q^15 + ((-12)*q^12 + ((-384)*q^9 + (-64)*q^6)))

private theorem int_lower (a : ℤ) : AtLeast (a:ℚ) 0 := by
  right
  change 0 ≤ padicValRat 2 (a:ℚ)
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private theorem AtLeast.mul_exact_unit {a b : ℚ} (ha : AtLeast a 0) (hb : Exact b 0) :
    AtLeast (a*b) 0 := by
  rcases ha with rfl|ha
  · exact Or.inl (zero_mul _)
  by_cases az : a=0
  · exact Or.inl (by rw [az,zero_mul])
  · exact (((exact_self az).mul hb).lower (by omega))

private theorem exceptional_z {q s u : ℚ} {z : ℤ} (hq : Exact q 0) (hs : Exact s (-1))
    (hu : Exact u 1) (ze : (z:ℚ)*q^2*normDen q s=12*u*s*zFactor q s) : Exact (z:ℚ) 0 := by
  have unitp (i : ℕ) : Exact (q^i) 0 := by simpa using hq.pow i
  have part {c : ℤ} (i : ℕ) : AtLeast ((c:ℚ)*q^i) 0 := (int_lower c).mul_exact_unit (unitp i)
  have other := ((unitp 15).lower le_rfl).add ((part (c:= -12) 12).add ((part (c:= -384) 9).add (part (c:= -64) 6)))
  have f : Exact (zFactor q s) (-2) :=
    (v27.mul (hs.pow 2)).add_of_lower other (by decide)
  have d : Exact (normDen q s) 0 := by
    have h := norm_val hq hs (w:=2) (k:=1) (Or.inr rfl) (by decide)
    norm_num at h
    exact h
  have rr := ((v12.mul hu).mul hs).mul f
  have zn : (z:ℚ)≠0 := by intro h; apply rr.1; rw [←ze,h]; simp
  have ll := (((exact_self zn).mul (unitp 2)).mul d).2
  rw [ze,rr.2] at ll
  exact ⟨zn,by omega⟩

private theorem int_dvd {a : ℤ} {j : ℕ} (h : (j:ℤ)≤val (a:ℚ)) : (2:ℤ)^j∣a := by
  apply (padicValInt_dvd_iff _ _).2
  right
  change (j:ℤ)≤padicValRat 2 (a:ℚ) at h
  rw [padicValRat.of_int] at h
  exact_mod_cast h

private theorem int_ndvd {a : ℤ} {j : ℕ} (h : Exact (a:ℚ) j) : ¬ (2:ℤ)^(j+1)∣a := by
  intro d
  have hn : a≠0 := by exact_mod_cast h.1
  have lo := ((padicValInt_dvd_iff (p:=2) (j+1) a).1 d).resolve_left hn
  have he := h.2
  change padicValRat 2 (a:ℚ)=_ at he
  rw [padicValRat.of_int] at he
  have hj : padicValInt 2 a=j := by exact_mod_cast he
  omega

private theorem parity_z {n x y z : ℤ} (hn : 2∣n) (hs : 2∣x+y)
    (pt : x^3+y^3+z^3=n) : 2∣z := by
  have d : 2∣x^3+y^3 := calc
    (2:ℤ) ∣ (x+y)*(x^2-x*y+y^2) := dvd_mul_of_dvd_left hs _
    _ = x^3+y^3 := by ring
  have dz : 2∣z^3 := (dvd_add_right d).mp (pt ▸ hn)
  exact Int.prime_two.dvd_of_dvd_pow dz

/-- The rational-scale quadratic construction cannot produce an integer triple at
targets with finite 2-adic valuation 1 or 2. The two chart identities express
the third intersection point of the line through the quadratic conjugates. -/
theorem obstruction {n x y z : ℤ} {q s u : ℚ} {w : ℤ}
    (hw : w=1 ∨ w=2) (nn : n≠0) (hn : padicValRat 2 (n:ℚ)=w)
    (qn : q≠0) (q8 : q^3+8≠0) (un : u≠0) (sn : s≠0) (num : u^3*s=(n:ℚ))
    (su : ((x+y:ℤ):ℚ)*normDen q s=108*u*s*q^6*(q^3+8)^2)
    (ze : (z:ℚ)*q^2*normDen q s=12*u*s*zFactor q s)
    (pt : x^3+y^3+z^3=n) : False := by
  have en : Exact (n:ℚ) w := ⟨by exact_mod_cast nn,hn⟩
  have ec := chart_sum_order qn q8 un sn hw en num su
  have nd : 2∣n := int_dvd (j:=1) (by have h := en.2; change 1≤_; omega)
  have sd : 2∣x+y := int_dvd (j:=1) (by change 1≤_; omega)
  have zd := parity_z nd sd pt
  obtain ⟨l,hl⟩ := zd
  have dz8 : (8:ℤ)∣z^3 := ⟨l^3,by rw [hl]; ring⟩
  rcases ec with hs|⟨hw2,hq,hs,hu,_⟩
  · have factor : x^3+y^3=(x+y)*(x^2-x*y+y^2) := by ring
    rcases hw with rfl|rfl
    · have ds : (4:ℤ)∣x+y := int_dvd (j:=2) (by change 2≤_; omega)
      apply int_ndvd (j:=1) en
      rw [←pt,factor]
      exact dvd_add (dvd_mul_of_dvd_left ds _) (dvd_trans (by decide : (4:ℤ)∣8) dz8)
    · have ds : (8:ℤ)∣x+y := int_dvd (j:=3) (by change 3≤_; omega)
      apply int_ndvd (j:=2) en
      rw [←pt,factor]
      exact dvd_add (dvd_mul_of_dvd_left ds _) dz8
  · have ez := exceptional_z ⟨qn,hq⟩ ⟨sn,hs⟩ ⟨un,hu⟩ ze
    exact int_ndvd (j:=0) ez ⟨l,hl⟩


/-- The six coefficients are the three coordinate pairs Aᵢ + Bᵢ√D
after clearing the shared denominator H, where D=−(q³+2)/6. -/
def H (q : ℚ) := 18*q^3*(q^3+8)
def A₁ (q s : ℚ) := -36*s - q^3*(q^6+40*q^3-32)
def A₂ (q s : ℚ) := -36*s + q^3*(q^6+40*q^3-32)
def A₃ (q s : ℚ) := -36*s*q
def B₁ (q s : ℚ) := -12*(3*s+4*q^3*(q^3+2))
def B₂ (q s : ℚ) := -12*(-3*s+4*q^3*(q^3+2))
def B₃ (q : ℚ) := -12*q^4*(q^3-16)

def S (q s : ℚ) := (B₁ q s)^3 + (B₂ q s)^3 + (B₃ q)^3
def L (q s : ℚ) := A₁ q s*(B₁ q s)^2 + A₂ q s*(B₂ q s)^2 + A₃ q s*(B₃ q)^2
private def f (q s : ℚ) := 54*s^2+7*q^15+168*q^12+1344*q^9+128*q^6

/-- The line parameter of the rational third intersection satisfies λS+3L=0.
This kernel identity also verifies that the conjugate pair at t²=−(q³+2)/6
lies on the specified cubic surface. -/
theorem secant_factorization (q s t : ℚ) :
    (A₁ q s+t*B₁ q s)^3 + (A₂ q s+t*B₂ q s)^3 +
      (A₃ q s+t*B₃ q)^3-s*(H q)^3 =
      (t^2+(q^3+2)/6)*(t*S q s+3*L q s) := by
  unfold A₁ A₂ A₃ B₁ B₂ B₃ H S L
  simp only [A₁,A₂,A₃,B₁,B₂,B₃]
  ring

private theorem affine_chart {q s u t : ℚ} {x y z : ℤ} (qn : q≠0) (q8 : q^3+8≠0)
    (sec : t*S q s+3*L q s=0)
    (cx : (x:ℚ)*H q=u*(A₁ q s+t*B₁ q s))
    (cy : (y:ℚ)*H q=u*(A₂ q s+t*B₂ q s))
    (cz : (z:ℚ)*H q=u*(A₃ q s+t*B₃ q)) :
    ((x+y:ℤ):ℚ)*normDen q s=108*u*s*q^6*(q^3+8)^2 ∧
    (z:ℚ)*q^2*normDen q s=12*u*s*zFactor q s := by
  have hh : H q≠0 := by unfold H; exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ qn)) q8
  have sv : S q s= -1728*q^3*normDen q s := by unfold S B₁ B₂ B₃ normDen; ring
  have lv : L q s= -1728*s*f q s := by unfold L A₁ A₂ A₃ B₁ B₂ B₃ f; ring
  rw [sv,lv] at sec
  have lt : t*q^3*normDen q s+3*s*f q s=0 := by linear_combination (-1/1728)*sec
  constructor
  · apply mul_right_cancel₀ hh
    push_cast
    simp only [H,A₁,A₂,B₁,B₂] at cx cy ⊢
    simp only [f,normDen] at lt ⊢
    linear_combination (216*s^2*(q^3+2)+q^6*(q^6+40*q^3-32)^2)*(cx+cy)-96*u*(q^3+2)*lt
  · apply mul_right_cancel₀ hh
    simp only [H,A₃,B₃] at cz ⊢
    simp only [f,normDen,zFactor] at lt ⊢
    linear_combination q^2*(216*s^2*(q^3+2)+q^6*(q^6+40*q^3-32)^2)*cz-12*u*q^3*(q^3-16)*lt

/-- For rational q, s, u and t, the secant construction produces no integral
triple for an integer n of 2-adic valuation 1 or 2. -/
theorem no_integer_quadratic_secant {n x y z : ℤ} {q s u t : ℚ} {w : ℤ}
    (hw : w=1 ∨ w=2) (nn : n≠0) (hn : padicValRat 2 (n:ℚ)=w)
    (qn : q≠0) (q8 : q^3+8≠0) (num : u^3*s=(n:ℚ))
    (sec : t*S q s+3*L q s=0)
    (cx : (x:ℚ)*H q=u*(A₁ q s+t*B₁ q s))
    (cy : (y:ℚ)*H q=u*(A₂ q s+t*B₂ q s))
    (cz : (z:ℚ)*H q=u*(A₃ q s+t*B₃ q)) : False := by
  have ne : (n:ℚ)≠0 := by exact_mod_cast nn
  have un : u≠0 := by rintro rfl; simp at num; exact ne num.symm
  have sn : s≠0 := by rintro rfl; simp at num; exact ne num.symm
  obtain ⟨su,ze⟩ := affine_chart qn q8 sec cx cy cz
  apply obstruction hw nn hn qn q8 un sn num su ze
  have hsec := secant_factorization q s t
  rw [sec,mul_zero,sub_eq_zero] at hsec
  have hh : H q≠0 := by unfold H; exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ qn)) q8
  have point : (x:ℚ)^3+(y:ℚ)^3+(z:ℚ)^3=(n:ℚ) := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hh)
    calc
      _ = ((x:ℚ)*H q)^3 + ((y:ℚ)*H q)^3 + ((z:ℚ)*H q)^3 := by ring
      _ = u^3*((A₁ q s+t*B₁ q s)^3+(A₂ q s+t*B₂ q s)^3+(A₃ q s+t*B₃ q)^3) := by rw [cx,cy,cz]; ring
      _ = _ := by rw [hsec,←num]; ring
  exact_mod_cast point

#print axioms no_integer_quadratic_secant
#print axioms secant_factorization

end ThreeCubesResearch.QuadraticTraceDescent
