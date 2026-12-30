"""Bundle the focused theorem using only Physlib and Mathlib imports."""
from pathlib import Path
base=Path(__file__).resolve().parent
def read(name):
    return (base.parent/'lean'/(name+'.lean')).read_text()
def parts(name,start,stop=None):
    return '\n'.join(read(name).splitlines()[start-1:stop]).strip()+'\n'
end='end SuperSymmetry.SU5.ChargeSpectrum\n'
lines=['''/-
Sharp cutoff for cyclic SU(5) charge spectra. Preprint v1.
Project initiated by Payden Miller. Formalization by OpenAI Codex.
Lean 4.37.1, Physlib b0285e50a1a074bc7e65040a1772118d915379a3.
Check the declarations Cut.sharp_cutoff, Cut.sharp_maximum, Cut.sharp_kahler
and Cut.sharp_top below. This file imports only Physlib and Mathlib.
Compile in the pinned Physlib project with
  lake env lean -DwarningAsError=true -o SharpCutoff.olean SharpCutoff.lean
  LEAN_PATH=".:$(lake env printenv LEAN_PATH)" leanchecker --verbose SharpCutoff
-/
''',read('ChargeIndex').replace('namespace SuperSymmetry','import Mathlib.Data.Int.GCD\nimport Mathlib.GroupTheory.OrderOfElement\nimport Mathlib.NumberTheory.ArithmeticFunction.Moebius\n\nnamespace SuperSymmetry'),
parts('Orders',4,104),end,
'namespace SuperSymmetry.SU5.ChargeSpectrum\nopen Finset\nvariable {n m : ℕ}\n',parts('Lifts',37,61),end,
parts('Delay',10,80),'end CyclicDelay\n',parts('Bound',4,79),end]
for name in ['Growth','Holes','Shape','Interval','Upper','Lower','Sharp','SharpTop']:
    lines.append('/- '+name+' -/\n'+parts(name,2))
lines.append((base/'inspect.txt').read_text())
(base/'SharpCutoff.lean').write_text('\n'.join(lines))
