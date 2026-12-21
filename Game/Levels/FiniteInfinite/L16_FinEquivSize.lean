import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 16
Title "要素数の一意性"

Introduction "
第13問の基底と第15問の帰納段階をどうつなぎますか。`revert m` で m をゴールに戻し、「どんな n に対しても成り立つ」こと全体を m についての命題と見ます。`apply TextII.natInduction` で二つの段階に分けられます。
"

/-- 要素数の一意性。 -/
Statement (m : ℕ) : ∀ n : ℕ, (Fin m ≃ Fin n) → m = n := by
  Hint "帰納する変数 {m} をゴールに戻し、「すべての自然数について」という形にします。"
  Hint (hidden := true) "入力例　`revert {m}`"
  revert m
  Hint "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint "最初は添字が 0 の場合です。"
  Hint (hidden := true) "入力例　`exact TextII.finSizeZero`"
  exact TextII.finSizeZero
  Hint "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.finSizeStep`"
  exact TextII.finSizeStep

NewTheorem TextII.finSizeStep TextII.natInduction
NewTactic «revert»

Conclusion "
### 紙の証明
相手の個数 n を任意のままにして、m について帰納法を使います。m が 0 なら、全単射の相手も空です。左側が m + 1 個なら右側にも元があるので、対応する一組を取り除けます。帰納法の仮定から残りの個数は等しく、一組を戻しても等しいままです。

この証明では要素数の一致を述べる既存の定理を使わずに済みました。Lean で公理への依存をたどると、番号を詰める `finSuccAboveEquiv` を通じて `Classical.choice` が現れます。

### 紙で考える課題
4 羽の鳩がそれぞれ 3 つの巣のどれかに入ります。同じ巣に少なくとも 2 羽が入ることを説明してください。もし別々の巣に入れたら、使われた巣と鳩をどう番号付けできますか。第16問を使う際は、使われなかった巣がある場合も考えましょう。
"
