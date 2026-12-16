import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 29
Title "対角線の番号付けは全射"

Introduction "
組 (a,b) の次は、b が正なら右隣の (a+1,b−1) です。b が 0 なら次の対角線の先頭に移ります。この規則で飛ばす番号がないか調べます。

式を整理して `∀ (b : ℕ), ∃ a, TextII.diagCode a = b` という形で考えてみましょう。
"

/-- 対角線の番号付けは全射。 -/
Statement : Function.Surjective TextII.diagCode := by
  Hint (strict := true) "全射の定義を開きます。各番号に原像があることが帰納する命題です。"
  Hint (hidden := true) (strict := true) "入力例　`unfold Function.Surjective`"
  unfold Function.Surjective
  Hint (strict := true) "基底と帰納段階に分けます。帰納する変数以外の量化はそのまま残します。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.natInduction`"
  apply TextII.natInduction
  Hint (strict := true) "最初は添字が 0 の場合です。組 (0, 0) が 0 に対応します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨(0, 0), rfl⟩`"
  exact ⟨(0, 0), rfl⟩
  Hint (strict := true) "任意の k で、k の場合から k + 1 の場合を導く補題を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.diagSurjStep`"
  exact TextII.diagSurjStep

NewTheorem TextII.diagSurjStep

Conclusion "
### 証明を振り返る
(0, 0) が番号 0 を実現します。ある番号の点から次の番号の点を作れるので、帰納法によりすべての自然数が現れます。
"
