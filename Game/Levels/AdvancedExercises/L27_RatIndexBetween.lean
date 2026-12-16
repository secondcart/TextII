import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 27
Title "異なる実数の間に現れる列挙の添字"

Introduction "有理数の稠密性は教科書が使用を認めている定理です。"

/-- 異なる実数の間に現れる列挙の添字。 -/
Statement {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  Hint "有理数の稠密性から二つの実数の間の有理数を取ります。"
  Hint (hidden := true) "入力例：`rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩`。変数名は画面に合わせてください。"
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  Hint "列挙の全射性からその有理数の添字を取ります。"
  Hint (hidden := true) "入力例：`rcases TextII.ratEnumSurj q with ⟨n,hn⟩`。変数名は画面に合わせてください。"
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  Hint "添字を証人にします。"
  Hint (hidden := true) "入力例：`refine ⟨n, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨n, ?_⟩
  Hint "有理数の等式で書き換えます。"
  Hint (hidden := true) "入力例：`rw [hn]`。変数名は画面に合わせてください。"
  rw [hn]
  Hint "二つの不等式をまとめます。"
  Hint (hidden := true) "入力例：`exact ⟨hx,hy⟩`。変数名は画面に合わせてください。"
  exact ⟨hx,hy⟩

NewTheorem TextII.ratEnumSurj exists_rat_btwn

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 有理数の稠密性から二つの実数の間の有理数を取ります。 Lean：`rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 列挙の全射性からその有理数の添字を取ります。 Lean：`rcases TextII.ratEnumSurj q with ⟨n,hn⟩`\n3. 現在のゴールに対応する証明操作を行う。 添字を証人にします。 Lean：`refine ⟨n, ?_⟩`\n4. 等式または同値を用いて書き換える。 有理数の等式で書き換えます。 Lean：`rw [hn]`\n5. 得られた証明を現在の結論に適用する。 二つの不等式をまとめます。 Lean：`exact ⟨hx,hy⟩`"
