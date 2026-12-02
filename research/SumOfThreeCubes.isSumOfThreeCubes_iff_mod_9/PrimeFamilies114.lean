import FixedPrimeForm

/-! Nine tangent families on the three-cubes surface at 114. They are
ordered by the cube cosets of their unit denominator values at 9 and 7. -/
namespace ThreeCubesResearch.PrimeFamilies114

open CubicPath TangentPencil FixedPrimeForm

def family : Fin 9 → Point ℤ :=
  ![![2405137389551, -10731365372628, 18403753149648, -11232521159616],
    ![10759340735, 54974102796, 108821137104, 63622366272],
    ![11938285, 158628654, 88813980, -5061130776],
    ![4879518631009, -62848478462796, 200411193582144, -187902081084096],
    ![4881831167, -17842612140, 20869218000, -3693168000],
    ![1024540604395, 27355822042500, 70637519718864, 50761886804928],
    ![20522427291450365, 173579770072731528, 5111306695264752576, 27171846602581022208],
    ![144383379151, -931992442344, 1952851758912, -1339906862592],
    ![2014303491700962206603, -11675915903111696785620, 31104108106650014729616, -16200907721039767444416]]

private def center : Fin 9 → Point ℤ :=
  ![![-2681, -1880, 3139, 353],
    ![77, 101, 290, 61],
    ![-77, -17, 148, 29],
    ![-2269, 1631, 2474, 409],
    ![-692, -287, 709, 23],
    ![-3457, 1106, 3539, 337],
    ![15887, 17336, 25907, 6157],
    ![-977, -680, 1099, 89],
    ![-237824, -145397, 302779, 46187]]

private def firstDirection : Fin 9 → Point ℤ :=
  ![![3718, 2581, -3638, 0],
    ![797, 287, -91, 0],
    ![-46, 110, 11, 0],
    ![-3302, 4138, 979, 0],
    ![2131, 1318, -2246, 0],
    ![5428, -3311, -4856, 0],
    ![15803, 21395, -15523, 0],
    ![-466, 1709, -286, 0],
    ![257755, 513046, -277334, 0]]

private def secondDirection : Fin 9 → Point ℤ :=
  ![![-1039, -406, 905, 1],
    ![247, -69, -4, 1],
    ![-155, 101, 45, 1],
    ![562, -1872, 344, 1],
    ![6, -144, 18, 1],
    ![2325, -312, -2187, 1],
    ![39907, -4716, -12889, 1],
    ![-5, -612, 239, 1],
    ![95494, -179023, -17631, 1]]

theorem family_verified (i : Fin 9) : Certified 114 (family i) ∧ Separated 114 (family i) := by
  apply of_tangent (P:=center i) (U:=firstDirection i) (V:=secondDirection i)
  all_goals try unfold On
  all_goals first
    | rw [Int.isCoprime_iff_gcd_eq_one]; fin_cases i <;> decide +kernel
    | fin_cases i <;> decide +kernel

theorem certified (i : Fin 9) : Certified 114 (family i) := (family_verified i).1

end ThreeCubesResearch.PrimeFamilies114
