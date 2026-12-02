package br.com.chess.game.boardgame;

// CONCLUÍDO

public abstract class Piece {
    //@ public model non_null Board boardModel;
    //@ public model nullable Position positionModel;

    protected /*@ spec_public nullable @*/ Position position; //@ in positionModel;
    private /*@ spec_public non_null @*/ Board board; //@ in boardModel;

    //@ private represents boardModel = board;
    //@ protected represents positionModel = position;

    //@ public instance initially positionModel == null;
    //@ public instance constraint boardModel == \old(boardModel);

    //@ public instance invariant boardModel != null;
    /*@ public instance invariant positionModel != null ==>
    @ (0 <= positionModel.getRow() && positionModel.getRow() < boardModel.rows &&
    @ 0 <= positionModel.getColumn() && positionModel.getColumn() < boardModel.columns);
    @*/

    /*@ public normal_behavior
    @ requires board != null;
    @ ensures this.boardModel == board;
    @ ensures this.positionModel == null;
    @*/
    public /*@ pure @*/ Piece(Board board) {
        this.board = board;
        position = null;
    }

    /*@ protected normal_behavior
    @ ensures \result == boardModel;
    @ assignable \nothing;
    @*/
    protected /*@ spec_pure @*/ Board getBoard() {
        return board;
    }

    /*@ public normal_behavior
    @ requires boardModel != null;
    @ assignable \nothing;
    @ ensures \result != null;
    @ ensures \result.length == boardModel.rows;
    @ ensures (\forall int i; 0 <= i && i < \result.length;
    @ \result[i] != null && \result[i].length == boardModel.columns);
    @*/
    public /*@ spec_pure @*/ abstract boolean[][] possibleMoves();

    /*@ public normal_behavior
    @ requires boardModel != null;
    @ requires position != null;
    @ requires 0 <= position.getRow() && position.getRow() < boardModel.rows;
    @ requires 0 <= position.getColumn() && position.getColumn() < boardModel.columns;
    @ assignable \nothing;
    @*/
    public /*@ pure @*/ boolean possibleMove(Position position) {
        return possibleMoves()[position.getRow()][position.getColumn()];
    }

    /*@ public normal_behavior
    @ requires boardModel != null;
    @ assignable \nothing;
    @*/
    public /*@ pure @*/ boolean isThereAnyPossibleMove() {
        boolean[][] mat = possibleMoves();
        /*@ loop_invariant 0 <= i && i <= mat.length;
        @ decreases mat.length - i;
        @*/
        for (int i = 0; i < mat.length; i++) {
            /*@ loop_invariant 0 <= j && j <= mat[i].length;
            @ decreases mat[i].length - j;
            @*/
            for (int j = 0; j < mat[i].length; j++) {
                if (mat[i][j]) {
                    return true;
                }
            }
        }
        return false;
    }
}