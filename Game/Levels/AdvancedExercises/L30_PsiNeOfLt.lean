import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 30
Title "異なる実数は比較列で区別できる"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

稠密性によって、異なる実数を必ず区別できる有理数が見つかります。
"

/-- 異なる実数は比較列で区別できる。 -/
Statement {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  Hint (strict := true) "二つの列が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二つの実数の間の有理数の添字を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.ratIndexBetween {hxy} with ⟨n,hx,hy⟩`"
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  Hint (strict := true) "等しい関数の第n成分を比較します。途中で使う `TextII.psi {x} {n} = TextII.psi {y} {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : TextII.psi {x} {n} = TextII.psi {y} {n} := congrArg (fun s : TextII.BitSeq => s {n}) {h}`"
  have hb : TextII.psi x n = TextII.psi y n := congrArg (fun s : TextII.BitSeq => s n) h
  Hint (strict := true) "小さい実数の比較ビットは0です。途中で使う `TextII.psi {x} {n} = false` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 := TextII.psiBitFalse {x} {n} (not_lt_of_ge (le_of_lt {hx}))`"
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  Hint (strict := true) "大きい実数の比較ビットは1です。途中で使う `TextII.psi {y} {n} = true` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 := TextII.psiBitTrue {y} {n} {hy}`"
  have h1 := TextII.psiBitTrue y n hy
  Hint (strict := true) "二つのビットの等号 false = true が得られるため、異なるコンストラクタの等号に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Bool.noConfusion ({h0}.symm.trans ({hb}.trans {h1}))`"
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

NewTheorem TextII.psiBitTrue

Conclusion "
### 証明を振り返る
x と y の間にある有理数を使うと、小さいほうとの比較は false、大きいほうとの比較は true です。その一か所で二つの列を区別できます。
"
