import Game.Levels.Implications.L01_VacuousImplication
import Game.Levels.Implications.L02_FalseConclusion
import Game.Levels.Implications.L03_ImpAsOr
import Game.Levels.Implications.L04_NegImp
import Game.Levels.Implications.L05_ContraIff
import Game.Levels.Implications.L06_FalseConverse
import Game.Levels.Implications.L07_EvenOfFour
import Game.Levels.Implications.L08_IffMp
import Game.Levels.Implications.L09_IffMpr
import Game.Levels.Implications.L10_IffAnd
import Game.Levels.Implications.L11_ApplyContra
import Game.Levels.Implications.L12_EvenOfSquare
import Game.Levels.Implications.L13_SquareContra
import Game.Levels.Implications.L14_FourDvdSquare
import Game.Levels.Implications.L15_NotNecessary
import Game.Levels.Implications.L16_EvenIffFourSquare
import Game.Levels.Implications.L17_ReviewVacuity

World "Implications"
Title "第3回　含意と同値"
Introduction "
### 第3回：含意と同値
含意が真でも結論が真とは限りません。P → Q が偽なのは P が真で Q が偽の場合だけです。

- 第1〜4問：偽の仮定、含意と選言、含意の否定
- 第5〜7問：対偶、逆の反例、必要条件と十分条件
- 第8〜11問：同値の方向を取り出し、証明済みの定理を応用する
- 第12〜17問：偶数と平方を使った対偶の確認、必要条件・十分条件、偽の仮定

P → Q では P が十分条件、Q が必要条件です。元と対偶、逆と裏はそれぞれ古典論理で同値です。裏と否定は別です。
Typewriterでは先頭のゴールから一手ずつ処理します。`exfalso` は仮定を追加しません。`h.mp` と `h.mpr` は tactic ではなく証明の項です。真理値表や日本語の確認問題も自分で考えてみましょう。
"
Conclusion "
必要条件と十分条件を見分けるには、使いたい方向の矢印を一本だけ書き出すと確かです。

次に学べるのは第4回「量化記号」です。
"
