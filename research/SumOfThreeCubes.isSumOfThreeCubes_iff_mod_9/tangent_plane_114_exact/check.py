"""Check exact ideal certificates and the logarithmic and finite search bounds."""

import os
import subprocess
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

from sieve import data
from reduce import main as reduce_height


def polynomial(coefficients):
    degree = len(coefficients) - 1
    return "+".join(
        f"({Fraction(value)})*x^{degree - index}"
        for index, value in enumerate(coefficients)
    )


def field_element(coefficients):
    return f"Mod({polynomial(coefficients)},p)"


def product_matrix(factors):
    return (
        "["
        + ";".join(
            f"{field_element(coefficients)},{int(exponent)}"
            for coefficients, exponent in factors
        )
        + "]"
    )


def check_ideals():
    lines = [
        "p=x^3-x^2-75295786778452*x+247180784041381863898;",
        "bn=nfinit(p);",
        'if(!polisirreducible(p)||#nfcertify(bn)!=0||bn.disc!=427313720696255702885308643932,error("field certification"));',
        Path(__file__).with_name("factorizations.gp").read_text(),
    ]
    for unit in data["units"]:
        lines.append(f"verify(bn,{product_matrix(unit)},1);")
    lines += [
        "pr5=idealprimedec(bn,5);pr19=idealprimedec(bn,19);",
        'if(vector(#pr5,i,pr5[i].f)!=[1,2]||vector(#pr19,i,pr19[i].f)!=[1],error("ideal list"));',
        "J=idealmul(bn,pr5[1],pr19[1]);",
    ]
    for target in data["targets"].values():
        lines += [
            f"f={polynomial(target['form'])};t={field_element(target['theta'])};",
            'if(subst(f,x,t)!=0||poldegree(lift(t))==0,error("root"));',
            'fracI=idealadd(bn,1,t);if(idealnorm(bn,fracI)*abs(pollead(f))!=1,error("norm"));',
            f"verify(bn,{product_matrix(target['generator'])},idealmul(bn,fracI,J));",
        ]
    lines += ['print("All fractional ideal certificates passed");', "quit;"]
    with TemporaryDirectory() as directory:
        program = Path(directory, "verify.gp")
        program.write_text("\n".join(lines))
        run = subprocess.run(
            [os.environ.get("GP", "gp"), "-f", "-q", "-s", "128M", str(program)],
            capture_output=True,
            text=True,
            check=True,
        )
    if (
        run.stderr.strip()
        or "All fractional ideal certificates passed" not in run.stdout
    ):
        raise RuntimeError(run.stderr + run.stdout)
    print(run.stdout, end="", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    check_ideals()
    reduce_height()
