import Dec28CubePoly

/-! An integer leading cube and a coprime cube divisor from the two factors. -/
namespace ThreeCubesResearch.CubeFactor

def seed (n m : ℤ) : ℤ := 27*n^2*m^3

def leading (u v : ℤ) : ℤ := v * expandRoot u * P (grown u)

theorem factor_unit (u : ℤ) : ∃ c : ℤ, factor u=1+u*c := by
  refine ⟨3855122432*(8*arg u^3-60*arg u^2+258*arg u-557)
    - (expandRoot u)^3*layer u,?_⟩
  unfold factor grown
  rw [sub_mul,one_mul]
  nth_rw 1 [layer]
  ring

theorem coprime_factor {u m : ℤ} (e : m ∣ u) : IsCoprime (factor u) m := by
  obtain ⟨c,hc⟩ := factor_unit u
  obtain ⟨d,hd⟩ := e
  refine ⟨1,-c*d,?_⟩
  rw [hc,hd]
  ring

theorem seed_eq {n m v : ℤ} (e : n*m = 3*v) : n*seed n m = 729*v^3 := by
  rw [seed,show n*(27*n^2*m^3)=27*(n*m)^3 by ring,e]
  ring

theorem lift {n m v : ℤ} (e : n*m = 3*v) :
    let u := seed n m
    ∃ r : ℤ, n=leading u v ^ 3 + factor u ^ 3 * r := by
  let u := seed n m
  have hc : IsCoprime (factor u) 3 := coprime_factor ⟨9*n^2*m^3,by unfold u seed;ring⟩
  have a : n*grown u*P (grown u)^3=729*leading u v^3 := by
    rw [grown,←mul_assoc,show n*u=729*v^3 from seed_eq e]
    unfold leading grown
    ring
  have h : factor u ^ 3 ∣ n-leading u v ^ 3 := by
    apply (show IsCoprime (factor u ^ 3) (3^6) from hc.pow).dvd_of_dvd_mul_left
    convert dvd_mul_of_dvd_right (product_cube u) n using 1
    linear_combination a
  obtain ⟨r,hr⟩ := h
  exact ⟨r, by unfold u at hr; omega⟩

end ThreeCubesResearch.CubeFactor
