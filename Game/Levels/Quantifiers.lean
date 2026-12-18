import Game.Levels.Quantifiers.L01_Universal
import Game.Levels.Quantifiers.L02_UniversalApply
import Game.Levels.Quantifiers.L03_ExistsWitness
import Game.Levels.Quantifiers.L04_ExistsApply
import Game.Levels.Quantifiers.L05_UniqueExists
import Game.Levels.Quantifiers.L06_RestrictedForall
import Game.Levels.Quantifiers.L07_RestrictedExists
import Game.Levels.Quantifiers.L08_ForallExists
import Game.Levels.Quantifiers.L09_ExistsForallFalse
import Game.Levels.Quantifiers.L10_SwapForall
import Game.Levels.Quantifiers.L11_SwapExists
import Game.Levels.Quantifiers.L12_NotBoundedForall
import Game.Levels.Quantifiers.L13_NotBoundedExists
import Game.Levels.Quantifiers.L14_EmptyForall
import Game.Levels.Quantifiers.L15_EmptyExists
import Game.Levels.Quantifiers.L16_NestedNegation
import Game.Levels.Quantifiers.L17_AdditiveInverse
import Game.Levels.Quantifiers.L18_NegatedInverseFalse
import Game.Levels.Quantifiers.L19_NotForall
import Game.Levels.Quantifiers.L20_NotExists
import Game.Levels.Quantifiers.L21_SquareNegation
import Game.Levels.Quantifiers.L22_NoMaximumNegation
import Game.Levels.Quantifiers.L23_NoMaximumWitness
import Game.Levels.Quantifiers.L24_PushNegation
import Game.Levels.Quantifiers.L25_SequenceNegation

World "Quantifiers"
Title "第4回　量化記号"
Introduction "
### 第4回：量化記号
「どの人にも相談相手がいる」と「全員に共通の相談相手がいる」は同じ意味でしょうか。`∀` と `∃` を読むときは、誰を先に決め、誰を後から選べるかに注目しましょう。

- 第1〜7問で、全称・存在・一意存在と、変数の範囲を集合に限る書き方を学びます。
- 第8〜11問で、量化記号の順序を入れ替えてもよい場合を調べます。
- 第12〜16問で、集合内の量化の否定と空集合を扱います。
- 第17〜20問で、否定文の真偽を考え、全体集合を使って型全体の否定法則を導きます。
- 第21〜25問で、平方の非負性、正の自然数の最大元、数列の収束を題材に否定を練習します。

第9・18・25問の最後には、式を自分の言葉で読み直す紙の課題があります。
"
Conclusion "
一人ずつ別の相談相手を選べても、全員に共通の相談相手がいるとは限りません。同じように、収束条件の否定では、許容誤差を一つ固定してから、開始番号に応じて反例の項を選びます。

量化を否定するときは、変数の順番と範囲を保ったまま、外側から `∀` と `∃` を入れ替え、最後に条件そのものを否定しましょう。

次に学べるのは第5回「恒真式と推論」です。
"
