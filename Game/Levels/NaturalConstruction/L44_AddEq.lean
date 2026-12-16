import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 44
Title "総仕上げ：自作の加法は通常の加法と一致する"

Introduction "
第二引数が 0 なら第一引数を返し、第二引数が一つ増えると答えも一つ増えるように加法を定めます。通常の加法との一致は第二引数に関して帰納します。

再帰は関数の定義、数学的帰納法は命題の証明です。二つの加法の一致を帰納法で示します。
"

/-- 総仕上げ：自作の加法は通常の加法と一致する。 -/
Statement (n k : ℕ) : TextII.addRec n k = n + k := by
  Hint (strict := true) "帰納する変数 {k} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) (strict := true) "入力例　`revert {k}`"
  revert k
  Hint (strict := true) "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint (strict := true) "最初は添字が 0 の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.addRecEqZero {n}`"
  exact TextII.addRecEqZero n
  Hint (strict := true) "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.addRecEqStep {n}`"
  exact TextII.addRecEqStep n

NewTheorem TextII.addRecEqStep TextII.addRecEq

Conclusion "
### 紙の証明
加える数 k に関して帰納する。0 を加えると、どちらの定義も元の数を返す。k のときに両者が一致すれば、k+1 のときはともにその共通の値の後者になり、一致する。
"
