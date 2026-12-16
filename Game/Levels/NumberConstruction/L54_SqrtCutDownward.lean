import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 54
Title "演習26.3(6)：平方根の切断は下に閉じている"

Introduction "演習26.3(6)：平方根の切断は下に閉じている。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(6)：平方根の切断は下に閉じている。 -/
Statement : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  Hint "任意の二つの元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx y hy`。変数名は画面に合わせてください。"
  intro x hx y hy
  Hint "仮定を展開します。"
  Hint (hidden := true) "入力例：`change x ≤ 0 ∨ x ^ 2 < 2 at hx`。変数名は画面に合わせてください。"
  change x ≤ 0 ∨ x ^ 2 < 2 at hx
  Hint "目標を展開します。"
  Hint (hidden := true) "入力例：`change y ≤ 0 ∨ y ^ 2 < 2`。変数名は画面に合わせてください。"
  change y ≤ 0 ∨ y ^ 2 < 2
  Hint (strict := true) "y が非正かどうかで場合分けします。"
  Hint (hidden := true) "入力例：`by_cases h : y ≤ 0`。変数名は画面に合わせてください。"
  by_cases h : y ≤ 0
  Hint "非正なら左側の条件です。"
  Hint (hidden := true) "入力例：`exact Or.inl h`。変数名は画面に合わせてください。"
  exact Or.inl h
  Hint "正の場合には平方を比較します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint (strict := true) "x は正です。"
  Hint (hidden := true) "入力例：`have hx0 : 0 < x := by linarith`。変数名は画面に合わせてください。"
  have hx0 : 0 < x := by linarith
  Hint (strict := true) "x の平方は2未満です。"
  Hint (hidden := true) "入力例：`have hs := hx.resolve_left (not_le_of_gt hx0)`。変数名は画面に合わせてください。"
  have hs := hx.resolve_left (not_le_of_gt hx0)
  Hint "正の数の平方の比較から結論します。"
  Hint (hidden := true) "入力例：`nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]`。変数名は画面に合わせてください。"
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

NewTheorem TextII.sqrtCutProper

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の二つの元を取ります。 Lean：`intro x hx y hy`\n2. 定義上等しい具体的な式に読み替える。 仮定を展開します。 Lean：`change x ≤ 0 ∨ x ^ 2 < 2 at hx`\n3. 定義上等しい具体的な式に読み替える。 目標を展開します。 Lean：`change y ≤ 0 ∨ y ^ 2 < 2`\n4. 命題の真偽で場合分けする。 y が非正かどうかで場合分けします。 Lean：`by_cases h : y ≤ 0`\n5. 得られた証明を現在の結論に適用する。 非正なら左側の条件です。 Lean：`exact Or.inl h`\n6. 選言の右側を示す。 正の場合には平方を比較します。 Lean：`right`\n7. 後で利用する中間結果を証明する。 x は正です。 Lean：`have hx0 : 0 < x := by linarith`\n8. 後で利用する中間結果を証明する。 x の平方は2未満です。 Lean：`have hs := hx.resolve_left (not_le_of_gt hx0)`\n9. 多項式の等式・不等式から結論を導く。 正の数の平方の比較から結論します。 Lean：`nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]`"
