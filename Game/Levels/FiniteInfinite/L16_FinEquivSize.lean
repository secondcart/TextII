import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 16
Title "要素数の一意性"

Introduction "
`revert m` で m をゴールの全称量化に戻してから、`apply TextII.natInduction` で二つの目標を作ります。基底と帰納段階には直前の補題を使えます。
"

/-- 要素数の一意性。 -/
Statement (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  Hint (strict := true) "帰納する変数 {m} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) (strict := true) "入力例　`revert {m}`"
  revert m
  Hint (strict := true) "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint (strict := true) "最初は添字が 0 の場合です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finSizeZero`"
  exact TextII.finSizeZero
  Hint (strict := true) "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.finSizeStep`"
  exact TextII.finSizeStep

NewTheorem TextII.finSizeStep TextII.natInduction
NewTactic «revert»

Conclusion "
### 紙の証明
m について帰納する。m = 0 なら空集合に対応する集合は空である。m+1 個のときは相手も空でなく、対応する一組を除けば m 個の場合に戻る。残りの個数が等しいので元の個数も等しい。
"
