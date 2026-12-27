import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 34
Title "正の自然数と整数は通常の順序では同型でない"

Introduction "
正の自然数と整数を、順序を保つ全単射で対応させることはできるでしょうか。第30問で全単射の候補を退けた手順を振り返りましょう。
"

/-- 正の自然数と整数は通常の順序では同型でない。 -/
Statement : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  Hint "順序を保つ全単射があると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "写像と、全単射であること、順序を保つことを取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨f, hf, hm⟩`"
  rcases h with ⟨f, hf, hm⟩
  Hint "全射性と順序の保存を第33問に渡すとどうなりますか。"
  Hint (hidden := true) "入力例　`exact TextII.noMonotoneSurj {f} {hm} {hf}.2`"
  exact TextII.noMonotoneSurj f hm hf.2

NewTheorem TextII.noMonotoneSurj

Conclusion "
### 証明を振り返る
正の自然数から整数への順序同型があれば、順序を保つ全射でもあるはずです。第33問により、そのような写像は存在しません。
"
