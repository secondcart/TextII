import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 30
Title "異なる実数は比較列で区別できる"

Introduction "稠密性によって、異なる実数を必ず区別できる有理数が見つかります。"

/-- 異なる実数は比較列で区別できる。 -/
Statement {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  Hint "二つの列が等しいと仮定します。"
  intro h
  Hint "二つの実数の間の有理数の添字を選びます。"
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  Hint "等しい関数の第n成分を比較します。"
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  Hint "小さい実数の比較ビットは0です。"
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  Hint "大きい実数の比較ビットは1です。"
  have h1 := TextII.psiBitTrue y n hy
  Hint "二つのビットの等号 false = true が得られるため、異なるコンストラクタの等号に矛盾します。"
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

NewTheorem TextII.psiBitTrue

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
