import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 34
Title "自然数と整数は通常の順序について同型でない"

Introduction "自然数と整数は通常の順序について同型でない。定義と既習の定理を一つずつ使いましょう。"

/-- 自然数と整数は通常の順序について同型でない。 -/
Statement : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  Hint "順序を保つ全単射があると仮定します。"
  intro h
  Hint "全単射と順序保存を取り出します。"
  rcases h with ⟨f, hf, hm⟩
  Hint "全射性だけで既に矛盾します。"
  exact TextII.noMonotoneSurj f hm hf.2

NewTheorem TextII.noMonotoneSurj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
