import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 51
Title "演習26.3(5)-B：閉じた下方集合は切断でない"

Introduction "演習26.3(5)-B：閉じた下方集合は切断でない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(5)-B：閉じた下方集合は切断でない。 -/
Statement (r : ℚ) : ¬ TextII.IsCut {q : ℚ | q ≤ r} := by
  Hint "切断であると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "境目自身が集合に入っています。"
  Hint (hidden := true) "入力例：`have hr : r ∈ (\\{q : ℚ | q ≤ r} : Set ℚ) := le_refl r`。変数名は画面に合わせてください。"
  have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r
  Hint "境目より大きい元が存在するはずです。"
  Hint (hidden := true) "入力例：`rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩`。変数名は画面に合わせてください。"
  rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change y ≤ r at hy`。変数名は画面に合わせてください。"
  change y ≤ r at hy
  Hint "矛盾です。"
  Hint (hidden := true) "入力例：`exact (not_lt_of_ge hy) hlt`。変数名は画面に合わせてください。"
  exact (not_lt_of_ge hy) hlt

NewTheorem TextII.cutTwoLarger

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 切断であると仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 境目自身が集合に入っています。 Lean：`have hr : r ∈ ({q : ℚ | q ≤ r} : Set ℚ) := le_refl r`\n3. 仮定を分解し、必要な証人や条件を取り出す。 境目より大きい元が存在するはずです。 Lean：`rcases h.2.2.2 r hr with ⟨y, hy, hlt⟩`\n4. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change y ≤ r at hy`\n5. 得られた証明を現在の結論に適用する。 矛盾です。 Lean：`exact (not_lt_of_ge hy) hlt`"
