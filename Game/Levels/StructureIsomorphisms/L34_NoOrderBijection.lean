import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 34
Title "自然数と整数は通常の順序について同型でない"

Introduction "自然数と整数は通常の順序について同型でない。定義と既習の定理を一つずつ使いましょう。"

/-- 自然数と整数は通常の順序について同型でない。 -/
Statement : ¬ ∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f := by
  Hint "順序を保つ全単射があると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "全単射と順序保存を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨f, hf, hm⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨f, hf, hm⟩
  Hint "全射性だけで既に矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.noMonotoneSurj f hm hf.2`。変数名は画面に合わせてください。"
  exact TextII.noMonotoneSurj f hm hf.2

NewTheorem TextII.noMonotoneSurj

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 順序を保つ全単射があると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 全単射と順序保存を取り出します。 Lean：`rcases h with ⟨f, hf, hm⟩`\n3. 得られた証明を現在の結論に適用する。 全射性だけで既に矛盾します。 Lean：`exact TextII.noMonotoneSurj f hm hf.2`"
