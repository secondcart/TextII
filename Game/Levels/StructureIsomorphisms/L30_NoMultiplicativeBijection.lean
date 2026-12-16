import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 30
Title "整数と偶数全体は乗法について同型でない"

Introduction "
乗法を保つ全射なら 1 の行き先は、すべての出力に掛けても値を変えません。偶数だけからなる集合にそのような元があるでしょうか。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 整数と偶数全体は乗法について同型でない。 -/
Statement : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  Hint (strict := true) "乗法を保つ全単射があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "写像と二つの性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨f, hf, hm⟩`"
  rcases h with ⟨f, hf, hm⟩
  Hint (strict := true) "全射性と乗法保存で矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.noMulSurj {f} {hf}.2 {hm}`"
  exact TextII.noMulSurj f hf.2 hm

NewTheorem TextII.noMulSurj

Conclusion "
### 証明を振り返る
乗法同型があれば、乗法を保つ全射が得られます。偶数の中に乗法単位元がないことからこの可能性は排除されます。
"
