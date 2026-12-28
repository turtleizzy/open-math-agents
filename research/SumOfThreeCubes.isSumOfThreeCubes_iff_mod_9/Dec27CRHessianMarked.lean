import Dec27CRHessianClear

/-! Exact nondegenerate inverse points are compatible after clearing
    denominators on any marked integral triple. -/
namespace ThreeCubesResearch.CRHessian.Fiber

variable {n k m l Y a v c r p q w g : ℤ} {x z h t u d : ℚ}

theorem compatible_gcd (pg : g≠0) (eg : g=c*(3*q)+r*(3*p))
    (ec : c*Y=m*v+p*l) (er : r*Y=m*a-q*l) :
    Compatible m l a v c r p q := by
  rw [eg] at pg
  have h1 := Int.gcd_dvd_left c r
  have h2 := Int.gcd_dvd_right c r
  have nz := ne_zero_of_dvd_ne_zero pg
    (dvd_add (dvd_mul_of_dvd_left h1 (3*q)) (dvd_mul_of_dvd_left h2 (3*p)))
  refine ⟨_,Int.gcdA c r,Int.gcdB c r,nz,?_,?_,?_⟩
  · linear_combination -(Int.gcd_eq_gcd_ab c r)
  · rw [←ec]
    exact dvd_mul_of_dvd_left h1 Y
  · rw [←er]
    exact dvd_mul_of_dvd_left h2 Y

theorem scaled_compatible (f : Scaled n a v c r p q w g h t u d)
    (en : n=k*m) (hk : k≠0) (ea : x+z=(k:ℚ)*l)
    (hit : Hit n x ((k:ℚ)*Y) z h t u) :
    Compatible m l a v c r p q ∧ g*l=3*m*w^2 := by
  have gn : G h (C n h t u) (j n h t u)≠0 := by
    apply right_ne_zero_of_mul (a:=d^2)
    rw [f.ge]
    exact_mod_cast f.gn
  have eq : (n:ℚ)=(k:ℚ)*m := by exact_mod_cast en
  have kp : (k:ℚ)≠0 := by exact_mod_cast hk
  obtain ⟨ef,es⟩ := (hit_iff _ _ _ _ _ _ _ gn).mp hit
  unfold First at ef
  unfold Second at es
  rw [ea] at ef es
  have ec : (c:ℚ)*Y=(m:ℚ)*v+(p:ℚ)*l := by
    apply mul_left_cancel₀ (show 3*(k:ℚ)≠0 by positivity)
    have fp := f.pn
    unfold P at fp
    rw [←f.cn,←f.un]
    linear_combination d*ef+3*d*u*eq+(k:ℚ)*l*fp
  have er : (r:ℚ)*Y=(m:ℚ)*a-(q:ℚ)*l := by
    apply mul_left_cancel₀ (show 3*(k:ℚ)≠0 by positivity)
    rw [←f.rn,←f.an]
    linear_combination d*es+3*d*A h t u*eq-(k:ℚ)*l*f.qn
  refine ⟨compatible_gcd (Y:=Y) f.gn f.det.1 (by exact_mod_cast ec) (by exact_mod_cast er),?_⟩
  have ha := hit.1
  rw [ea] at ha
  have cl : (g:ℚ)*l=3*(m:ℚ)*(w:ℚ)^2 := by
    apply mul_left_cancel₀ kp
    rw [←f.ge,←f.wn]
    linear_combination d^2*ha+3*d^2*W n h t u*eq
  exact_mod_cast cl

theorem marked (en : n=k*m) (hn : n≠0) (ea : x+z=(k:ℚ)*l)
    (cube : x^3+((k:ℚ)*Y)^3+z^3=n) (diff : x≠z)
    (hg : G h (C n h t u) (j n h t u)≠0)
    (hit : Hit n x ((k:ℚ)*Y) z h t u) :
    ∃ a v c r p q w g : ℤ, ∃ d : ℚ, Scaled n a v c r p q w g h t u d ∧
      Compatible m l a v c r p q ∧ g*l=3*m*w^2 := by
  have hk : k≠0 := left_ne_zero_of_mul (show k*m≠0 by rwa [←en])
  obtain ⟨s,hs⟩ := hit_square _ _ _ _ _ _ _ (by exact_mod_cast hn) cube diff hg hit
  obtain ⟨a,v,c,r,p,q,w,g,d,f⟩ := scale_exists n h t u s hs hg
  exact ⟨a,v,c,r,p,q,w,g,d,f,scaled_compatible f en hk ea hit⟩

#print axioms compatible_gcd
#print axioms scaled_compatible
#print axioms marked
end ThreeCubesResearch.CRHessian.Fiber
