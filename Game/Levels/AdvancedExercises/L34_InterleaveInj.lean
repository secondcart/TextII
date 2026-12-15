import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 34
Title "無限列の交互配置は単射"

Introduction "順序対の外延性と関数の外延性を組み合わせます。"

/-- 無限列の交互配置は単射。 -/
Statement : Function.Injective TextII.interleave := by
  Hint "配置結果が等しいと仮定します。"
  intro p q h
  Hint "順序対の等号を二つの成分の等号に帰着します。"
  apply Prod.ext
  Hint "第一の列を関数の外延性で比較します。"
  funext n
  Hint "偶数添字での等号を得ます。"
  have he : TextII.interleave p (2 * n) = TextII.interleave q (2 * n) := congrArg (fun s : TextII.BitSeq => s (2 * n)) h
  Hint "第一の列に戻します。"
  rw [TextII.interleaveEven p n, TextII.interleaveEven q n] at he
  Hint "得られた成分の等号を使います。"
  exact he
  Hint "第二の列も関数の外延性で比較します。"
  funext n
  Hint "奇数添字での等号を得ます。"
  have he : TextII.interleave p (2 * n + 1) = TextII.interleave q (2 * n + 1) := congrArg (fun s : TextII.BitSeq => s (2 * n + 1)) h
  Hint "第二の列に戻します。"
  rw [TextII.interleaveOdd p n, TextII.interleaveOdd q n] at he
  Hint "成分の等号が目標です。"
  exact he

NewTheorem TextII.interleaveOdd

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。"
