import Game.Doc.CoreObjects
import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 30
Title "異なる実数は比較列で区別できる"

Introduction "
`x < y` のとき、二つの比較列の違いを一か所で示すにはどこを調べればよいでしょうか。

第27問で得た位置に、第28・29問のビットの読み方を当てはめましょう。
"

/-- 異なる実数は比較列で区別できる。 -/
Statement {x y : ℝ} (hxy : x < y) : TextII.psi x ≠ TextII.psi y := by
  Hint "二つの比較列が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "`{x}` と `{y}` の間にある有理数の番号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.ratIndexBetween {hxy} with ⟨n,hx,hy⟩`"
  rcases TextII.ratIndexBetween hxy with ⟨n,hx,hy⟩
  Hint (strict := true) "`congrFun` で `{h}` を位置 `{n}` でのビットの等号にします。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : TextII.psi {x} {n} = TextII.psi {y} {n} := congrFun {h} {n}`"
  have hb : TextII.psi x n = TextII.psi y n := congrFun h n
  Hint (strict := true) "`{hx}` から、その有理数は `{x}` より小さくないと分かります。第28問を使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 := TextII.psiBitFalse {x} {n} (not_lt_of_ge (le_of_lt {hx}))`"
  have h0 := TextII.psiBitFalse x n (not_lt_of_ge (le_of_lt hx))
  Hint (strict := true) "`{hy}` を第29問に渡すと、`{y}` の側のビットはどうなりますか。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 := TextII.psiBitTrue {y} {n} {hy}`"
  have h1 := TextII.psiBitTrue y n hy
  Hint "`{h0}` を逆向きにして `{hb}`、`{h1}` とつなぐと、異なる二つのビットが等しくなってしまいます。"
  Hint (hidden := true) "入力例　`exact Bool.noConfusion ({h0}.symm.trans ({hb}.trans {h1}))`"
  exact Bool.noConfusion (h0.symm.trans (hb.trans h1))

NewDefinition Bool.noConfusion
NewTheorem TextII.psiBitTrue

Conclusion "
### 証明を振り返る
`x < q < y` を満たす有理数 `q` の位置で、`ψ(x)` の値は `false`、`ψ(y)` の値は `true` です。したがって二本の列は異なります。
"
