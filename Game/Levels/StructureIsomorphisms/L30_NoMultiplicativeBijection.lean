import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 30
Title "整数と偶数全体は乗法について同型でない"

Introduction "整数と偶数全体は乗法について同型でない。定義と既習の定理を一つずつ使いましょう。"

/-- 整数と偶数全体は乗法について同型でない。 -/
Statement : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  Hint "乗法を保つ全単射があると仮定します。"
  intro h
  Hint "写像と二つの性質を取り出します。"
  rcases h with ⟨f, hf, hm⟩
  Hint "全射性と乗法保存で矛盾します。"
  exact TextII.noMulSurj f hf.2 hm

NewTheorem TextII.noMulSurj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
