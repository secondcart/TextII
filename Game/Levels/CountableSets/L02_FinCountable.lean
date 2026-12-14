import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 2
Title "有限型も可算である"

Introduction "有限型も可算である。各段階で仮定とゴールの対応を確認しましょう。"

/-- 有限型も可算である。 -/
Statement : Countable (Fin 3) := by
  Hint "自然数への単射を構成する目標に変えます。"
  apply (countable_iff_exists_injective (Fin 3)).mpr
  Hint "番号の値を自然数として取り出す写像を選びます。"
  refine ⟨fun i : Fin 3 => i.val, ?_⟩
  Hint "二つの値が等しいと仮定します。"
  intro a b hab
  Hint "有限型の元の等号を値の等号に帰着します。"
  apply Fin.ext
  Hint "仮定がまさに値の等号です。"
  exact hab


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
