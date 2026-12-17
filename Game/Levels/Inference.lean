import Game.Levels.Inference.L01_Peirce
import Game.Levels.Inference.L02_BoolImplication
import Game.Levels.Inference.L03_NotTautology
import Game.Levels.Inference.L04_ImplicationConstructive
import Game.Levels.Inference.L05_DoubleNegation
import Game.Levels.Inference.L06_DeMorganAndDirection
import Game.Levels.Inference.L07_DeMorganOrReview
import Game.Levels.Inference.L08_IffAndReview
import Game.Levels.Inference.L09_ModusPonens
import Game.Levels.Inference.L10_ForwardReasoning
import Game.Levels.Inference.L11_KeepHypothesis
import Game.Levels.Inference.L12_PonensTautology
import Game.Levels.Inference.L13_ModusTollens
import Game.Levels.Inference.L14_AffirmingConsequent
import Game.Levels.Inference.L15_ConstructiveWitness
import Game.Levels.Inference.L16_ClassicalWitness
import Game.Levels.Inference.L17_DecidableExcludedMiddle
import Game.Levels.Inference.L18_TruthTableEquivalence
import Game.Levels.Inference.L19_PropEquivalenceReview
import Game.Levels.Inference.L20_PonensExercise
import Game.Levels.Inference.L21_DenyingAntecedent

World "Inference"
Title "第5回　恒真式と推論"
Introduction "
### 第5回：恒真式と推論
どの真理値の組合せでも真になる論理式と、そうでない論理式を区別し、証明を支える推論規則を学びます。

- 第1〜3問：排中律で示すパースの法則、`Bool` で作る含意の真理値表、恒真式にならない例
- 第4〜8問：代表的な論理同値と古典論理の復習
- 第9〜14問：前件肯定・後件否定、前向き推論と後ろ向き推論、誤った推論
- 第15〜17問：存在証明と決定可能性
- 第18〜21問：真理値表、前件肯定、前件否定の反例

`apply` はゴールから前提へ戻り、`apply ... at` は仮定から新しい事実を導きます。第9・10・20問は同じ命題を異なる書き方で証明し、違いを理解するための意図的な反復です。第4・6問では一般の古典論理を必要としない方向を取り出します。証明は先頭のゴールから一手ずつ処理してください。
"
Conclusion "
反例では、すべての前提が真になり結論だけが偽になる場合を探しました。

次に学べるのは第6回「集合と要素」です。
"
