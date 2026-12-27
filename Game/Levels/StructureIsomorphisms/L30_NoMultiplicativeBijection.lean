import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 30
Title "整数と偶数全体は乗法について同型でない"

Introduction "
第29問では単射性を使いませんでした。乗法を保つ全単射があるという仮定のうち、どの部分を使えば矛盾するでしょうか。
"

/-- 整数と偶数全体は乗法について同型でない。 -/
Statement : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  Hint "乗法を保つ全単射が存在すると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "写像、全単射性、乗法の保存を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨f, hf, hm⟩`"
  rcases h with ⟨f, hf, hm⟩
  Hint "全単射性のうち全射性を取り出し、第29問に渡しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.noMulSurj {f} {hf}.2 {hm}`"
  exact TextII.noMulSurj f hf.2 hm

NewTheorem TextII.noMulSurj

Conclusion "
### 証明を振り返る
整数全体と偶数全体は加法について同型です。一方、乗法を保つ全射が存在しないので、乗法については同型になりません。

### 紙で考える課題
整数全体から偶数全体への加法同型を、`n ↦ 2n` のほかにもう一つ見つけましょう。さらに、`1` の行き先と全射性に注目して、加法同型がこの二つに限られることを示してください。
"
