import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 30
Title "整数と偶数全体は乗法について同型でない"

Introduction "整数と偶数全体は乗法について同型でない。定義と既習の定理を一つずつ使いましょう。"

/-- 整数と偶数全体は乗法について同型でない。 -/
Statement : ¬ ∃ f : ℤ → TextII.EvenInt, Function.Bijective f ∧ ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val := by
  Hint "乗法を保つ全単射があると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "写像と二つの性質を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨f, hf, hm⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨f, hf, hm⟩
  Hint "全射性と乗法保存で矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.noMulSurj f hf.2 hm`。変数名は画面に合わせてください。"
  exact TextII.noMulSurj f hf.2 hm

NewTheorem TextII.noMulSurj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 乗法を保つ全単射があると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 写像と二つの性質を取り出します。 Lean：`rcases h with ⟨f, hf, hm⟩`\n3. 得られた証明を現在の結論に適用する。 全射性と乗法保存で矛盾します。 Lean：`exact TextII.noMulSurj f hf.2 hm`"
