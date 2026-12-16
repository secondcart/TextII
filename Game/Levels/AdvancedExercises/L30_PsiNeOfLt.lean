import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 30
Title "異なる実数は比較列で区別できる"

Introduction "稠密性によって、異なる実数を必ず区別できる有理数が見つかります。"

/-- 異なる実数は比較列で区別できる。 -/
Statement {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  Hint "二つの列が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二つの実数の間の有理数の添字を選びます。"
  Hint (hidden := true) "入力例：`rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩`。変数名は画面に合わせてください。"
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  Hint (strict := true) "等しい関数の第n成分を比較します。"
  Hint (hidden := true) "入力例：`have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h`。変数名は画面に合わせてください。"
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  Hint (strict := true) "小さい実数の比較ビットは0です。"
  Hint (hidden := true) "入力例：`have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))`。変数名は画面に合わせてください。"
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  Hint (strict := true) "大きい実数の比較ビットは1です。"
  Hint (hidden := true) "入力例：`have h1 := TextII.psiBitTrue y n hy`。変数名は画面に合わせてください。"
  have h1 := TextII.psiBitTrue y n hy
  Hint "二つのビットの等号 false = true が得られるため、異なるコンストラクタの等号に矛盾します。"
  Hint (hidden := true) "入力例：`exact Bool.noConfusion (h0.symm.trans (hb.trans h1))`。変数名は画面に合わせてください。"
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

NewTheorem TextII.psiBitTrue

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの列が等しいと仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 二つの実数の間の有理数の添字を選びます。 Lean：`rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩`\n3. 後で利用する中間結果を証明する。 等しい関数の第n成分を比較します。 Lean：`have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h`\n4. 後で利用する中間結果を証明する。 小さい実数の比較ビットは0です。 Lean：`have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))`\n5. 後で利用する中間結果を証明する。 大きい実数の比較ビットは1です。 Lean：`have h1 := TextII.psiBitTrue y n hy`\n6. 得られた証明を現在の結論に適用する。 二つのビットの等号 false = true が得られるため、異なるコンストラクタの等号に矛盾します。 Lean：`exact Bool.noConfusion (h0.symm.trans (hb.trans h1))`"
