import Lake
open Lake DSL

package oai_totient where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
require PrimeNumberTheoremAnd from git
  "https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git" @ "c39a751132c88b6e8080b74c74023fd95b3d8be0"

@[default_target]
lean_lib OAI where
  globs := #[.andSubmodules `OAI.NumberTheory.TotientAsymptotic, .andSubmodules `OAI.NumberTheory.TotientFibers]

-- pins matching openai/math 25d68c0 lean/lake-manifest.json (transitive deps of PrimeNumberTheoremAnd)
require PrimeCert from git
  "https://github.com/b-mehta/PrimeCert.git" @ "0803c2f6bd289c09704c7d352bb8fcf770cbb9b2"
require leancert from git
  "https://github.com/alerad/leancert.git" @ "7f91b6eb3567437f6cfac03ed279706603ee22f4"

-- agent K additions (Erdős #417 port); not part of OpenAI's project
lean_lib Erdos417 where
  globs := #[.andSubmodules `Erdos417]
lean_lib Check
