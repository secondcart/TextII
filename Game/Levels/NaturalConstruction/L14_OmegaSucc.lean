import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 14
Title "ω は後者について閉じている"

Introduction "
`x` がすべての候補に残るとします。その後者 `s x` も、一つも漏れずに同じ候補に入るでしょうか。
"

/-- ω は後者について閉じている。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (x : U) (hx : x ∈ TextII.omegaOf z s I) : s x ∈ TextII.omegaOf z s I := by
  Hint "`{s} {x}` について第12問の所属条件を逆向きに使います。"
  Hint (hidden := true) "入力例　`apply (TextII.memOmega {z} {s} {I} ({s} {x})).mpr`"
  apply (TextII.memOmega z s I (s x)).mpr
  Hint "候補を一つ固定し、包含と帰納性を仮定します。"
  Hint (hidden := true) "入力例　`intro J hJI hJ`"
  intro J hJI hJ
  Hint (strict := true) "今度は第12問の順方向で、`{hx}` から `{x} ∈ {J}` を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hxJ : {x} ∈ {J} := (TextII.memOmega {z} {s} {I} {x}).mp {hx} {J} {hJI} {hJ}`"
  have hxJ : x ∈ J := (TextII.memOmega z s I x).mp hx J hJI hJ
  Hint "`{J}` の中で、もとの元から後者に進む規則を使いましょう。"
  Hint (hidden := true) "入力例　`exact {hJ}.2 {x} {hxJ}`"
  exact hJ.2 x hxJ

NewTheorem TextII.omegaSucc
DisabledTheorem TextII.omegaSucc

Conclusion "
### 証明を振り返る
候補 `J` を固定すると、`x ∈ ω` から `x ∈ J` が得られます。`J` は帰納的なので `s x ∈ J` です。これがどの候補でも成り立つため、`s x ∈ ω` です。
"
