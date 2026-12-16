import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 34
Title "自然数と整数は通常の順序について同型でない"

Introduction "
最小元の存在は順序を保つ全射で引き継がれます。正の自然数には最小元があり、整数にはないという違いを使います。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 自然数と整数は通常の順序について同型でない。 -/
Statement : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  Hint (strict := true) "順序を保つ全単射があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全単射と順序保存を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨f, hf, hm⟩`"
  rcases h with ⟨f, hf, hm⟩
  Hint (strict := true) "全射性だけで既に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.noMonotoneSurj {f} {hm} {hf}.2`"
  exact TextII.noMonotoneSurj f hm hf.2

NewTheorem TextII.noMonotoneSurj

Conclusion "
### 証明を振り返る
正の自然数には最小元 1 があります。整数ではどの候補も 1 引けばさらに小さくなるため、最小元を保つ全射を作れません。
"
